import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Short arcs on circles and hyperbolas under Vojta's conjecture

Checked with Lean 4.28.0 and mathlib v4.28.0. The external inputs are the height identities and
estimates for the fixed diagonal blow-up, and the bounded-degree truncated
Vojta assertion specialized to that blow-up. They are separate parameters;
neither a global axiom nor a proof of an unproved conjecture is introduced.

Correspondence with the article:
* §2: TruncatedVojtaOnDiagonal. The divisor count is truncated once per place.
* §3: DiagonalHeights, exists_distinct_off_exception, nearby_divisors.
* §4: ruzsa, circle_disks, circle_short_arcs, cilleruelo_granville_axis.

The arithmetic/analytic consequences are written with proof terms, not
postulated as part of the geometric interface.
-/

open scoped BigOperators
noncomputable section

namespace ShortArcsVojta

inductive Ground where
  | rational
  | gaussian
  deriving DecidableEq

/-- The complex embedding of a pair of Gaussian-integer coordinates. -/
def gaussianPoint (a b : ℤ) : ℂ := ⟨(a : ℝ), (b : ℝ)⟩

def Integral (k : Ground) (z : ℂ) : Prop :=
  ∃ a b : ℤ, z = gaussianPoint a b ∧ (k = .rational → b = 0)

def IntegralDivides (k : Ground) (N : ℕ) (z : ℂ) : Prop :=
  Integral k z ∧ ∃ w : ℂ, Integral k w ∧ z * w = (N : ℂ)

def GoodTuple (k : Ground) (m N : ℕ) (z : Fin m → ℂ) : Prop :=
  Function.Injective z ∧ (∀ i, z i ≠ 0) ∧ ∀ i, IntegralDivides k N (z i)

/-- If a homogeneous exception polynomial over the base field is chosen,
its complex embedding provides the polynomial used below. -/
abbrev TuplePolynomial (m : ℕ) := MvPolynomial (Fin m) ℂ

def radical (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

private lemma log_radical_le (N : ℕ) (hN : 0 < N) :
    Real.log (radical N : ℝ) ≤ Real.log (N : ℝ) := by
  have hd : radical N ∣ N := Nat.prod_primeFactors_dvd N
  have hn : radical N ≠ 0 := by
    intro hz
    rw [hz] at hd
    exact hN.ne' (by simpa using hd)
  have hp : (0 : ℝ) < (radical N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hle : (radical N : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN hd
  exact Real.log_le_log hp hle

/-!
The following structure records just the standard geometric input for
π : Bl_[1:...:1] P^(m-1) → P^(m-1), with E exceptional,
D the full strict transform of the coordinate boundary and A = π*O(1).
All estimates use absolute heights. The coordinate boundary misses the
centre. Its normalized count is ≤ log(rad N) because a finite place
with a unit in every coordinate contributes zero and each remaining
place contributes at most its log norm. The sum of residue degrees
over p is at most the degree of the base field.

For arch_exceptional, U bounds the ordinary-modulus differences from one
coordinate. The article's local function is log(max |z_j| / max |z_j-z_i|).
The finite contributions from E are nonnegative in the indicated metric.
-/
structure DiagonalHeights (k : Ground) (m : ℕ) where
  hK : (Fin m → ℂ) → ℝ
  hD : (Fin m → ℂ) → ℝ
  hE : (Fin m → ℂ) → ℝ
  hA : (Fin m → ℂ) → ℝ
  nD : (Fin m → ℂ) → ℝ
  primeContribution : (Fin m → ℂ) → ℕ → ℝ
  Ccanonical : ℝ
  Cexceptional : ℝ
  Chyperplane : ℝ
  /-- K_X + D is linearly equivalent to (m-2) E, up to height normalization. -/
  log_canonical : ∀ {N : ℕ} {z : Fin m → ℂ}, GoodTuple k m N z →
    ((m : ℝ) - 2) * hE z ≤ hK z + hD z + Ccanonical
  arch_exceptional : ∀ {N : ℕ} {z : Fin m → ℂ}, GoodTuple k m N z →
    ∀ (i : Fin m) {U : ℝ}, 0 < U → (∀ j, ‖z j - z i‖ ≤ U) →
    Real.log ‖z i‖ - Real.log U ≤ hE z + Cexceptional
  integral_hyperplane : ∀ {N : ℕ} {z : Fin m → ℂ}, GoodTuple k m N z →
    ∀ {U : ℝ}, 0 < U → (∀ j, ‖z j‖ ≤ U) →
    hA z ≤ Real.log U + Chyperplane
  /-- All primes away from N have unit coordinates. Group the model's
  remaining contributions by the rational prime below them. -/
  boundary_support : ∀ {N : ℕ} {z : Fin m → ℂ}, 0 < N →
    GoodTuple k m N z →
    nD z ≤ ∑ p ∈ N.primeFactors, primeContribution z p
  /-- Truncation is once per place. This bound uses the sum of the
  residue degrees above p, divided by the degree of the base field. -/
  boundary_prime : ∀ {N : ℕ} {z : Fin m → ℂ}, GoodTuple k m N z →
    ∀ p ∈ N.primeFactors, primeContribution z p ≤ Real.log (p : ℝ)

private lemma truncated_boundary {k : Ground} {m : ℕ} (H : DiagonalHeights k m)
    {N : ℕ} {z : Fin m → ℂ} (hN : 0 < N) (hz : GoodTuple k m N z) :
    H.nD z ≤ Real.log (radical N : ℝ) := by
  have hp : ∀ p ∈ N.primeFactors, (p : ℝ) ≠ 0 := by
    intro p hp'
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp'
    exact_mod_cast hprime.ne_zero
  calc
    H.nD z ≤ ∑ p ∈ N.primeFactors, H.primeContribution z p :=
      H.boundary_support hN hz
    _ ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum (H.boundary_prime hz)
    _ = Real.log (radical N : ℝ) := by
      unfold radical
      rw [Nat.cast_prod, Real.log_prod hp]

/-- Relative-degree-one instance of the conjecture in §2, with the
exceptional locus projected to projective space and contained in a
hypersurface. The discriminant term is absorbed in C, as k is fixed. -/
def TruncatedVojtaOnDiagonal {k : Ground} {m : ℕ}
    (H : DiagonalHeights k m) : Prop :=
  ∀ τ : ℝ, 0 < τ →
    ∃ (F : TuplePolynomial m) (C : ℝ), F ≠ 0 ∧
      ∀ (N : ℕ) (z : Fin m → ℂ), 0 < N → GoodTuple k m N z →
        MvPolynomial.eval z F ≠ 0 →
        H.hK z + H.hD z ≤ H.nD z + τ * H.hA z + C

/-- Explicit external input package, one instance for each fixed dimension. -/
def VojtaInputs (k : Ground) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ H : DiagonalHeights k m, TruncatedVojtaOnDiagonal H

section Grid

private def orderedPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

def vandermonde (m : ℕ) : TuplePolynomial m :=
  ∏ ij ∈ orderedPairs m, (MvPolynomial.X ij.1 - MvPolynomial.X ij.2)

private lemma prod_nonzero {ι R : Type*} [CommMonoidWithZero R] [NoZeroDivisors R]
    [Nontrivial R] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_ne_zero (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma prod_zero_of_mem {ι R : Type*} [CommMonoidWithZero R]
    {s : Finset ι} {f : ι → R} {i : ι} (hi : i ∈ s) (hz : f i = 0) :
    (∏ j ∈ s, f j) = 0 := by
  classical
  rw [← Finset.insert_erase hi, Finset.prod_insert (Finset.notMem_erase i s), hz, zero_mul]

private lemma vandermonde_ne_zero (m : ℕ) : vandermonde m ≠ 0 := by
  classical
  apply prod_nonzero
  intro ij hij
  have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  intro hz
  let a : Fin m → ℂ := fun i => if i = ij.1 then 1 else 0
  have h := congrArg (MvPolynomial.eval a) hz
  simp [a, ne_of_gt hlt] at h

private lemma exists_eval_ne_zero {m : ℕ} (G : TuplePolynomial m) (hG : G ≠ 0)
    (B : Finset ℂ) (hB : G.totalDegree < B.card) :
    ∃ z : Fin m → ℂ, (∀ i, z i ∈ B) ∧ MvPolynomial.eval z G ≠ 0 := by
  classical
  by_contra h
  apply hG
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ => B)
  · intro i
    exact (MvPolynomial.degreeOf_le_totalDegree G i).trans_lt hB
  · intro z hz
    by_contra he
    exact h ⟨z, hz, he⟩

/-- The exceptional polynomial times the Vandermonde is nonzero.
A sufficiently large Cartesian grid therefore contains a distinct tuple
whose lift avoids the chosen exceptional set. -/
theorem exists_distinct_off_exception {m : ℕ}
    (F : TuplePolynomial m) (hF : F ≠ 0) (B : Finset ℂ)
    (hB : (F * vandermonde m).totalDegree < B.card) :
    ∃ z : Fin m → ℂ, (∀ i, z i ∈ B) ∧ Function.Injective z ∧
      MvPolynomial.eval z F ≠ 0 := by
  classical
  obtain ⟨z, hzB, hz⟩ := exists_eval_ne_zero (F * vandermonde m)
    (mul_ne_zero hF (vandermonde_ne_zero m)) B hB
  rw [map_mul] at hz
  have heF : MvPolynomial.eval z F ≠ 0 := by
    intro h
    exact hz (by rw [h, zero_mul])
  have heV : MvPolynomial.eval z (vandermonde m) ≠ 0 := by
    intro h
    exact hz (by rw [h, mul_zero])
  have hprod : (∏ ij ∈ orderedPairs m, (z ij.1 - z ij.2)) ≠ 0 := by
    simpa [vandermonde] using heV
  refine ⟨z, hzB, ?_, heF⟩
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (hprod (prod_zero_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩)
      (sub_eq_zero.mpr hij)))
  · exact heq
  · exact False.elim (hprod (prod_zero_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩)
      (sub_eq_zero.mpr hij.symm)))

end Grid

section Bounds

private lemma divides_ne_zero {k : Ground} {N : ℕ} (hN : 0 < N)
    {z : ℂ} (hz : IntegralDivides k N z) : z ≠ 0 := by
  obtain ⟨_, w, _, hw⟩ := hz
  intro h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  exact hN' (by simpa [h] using hw.symm)

private lemma norm_le_center_add {z c : ℂ} {d : ℝ} (hz : ‖z-c‖ ≤ d) :
    ‖z‖ ≤ ‖c‖ + d := by
  calc
    ‖z‖ = ‖(z-c)+c‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ ‖c‖ + d := by linarith

private lemma center_norm_le {z c : ℂ} {d : ℝ} (hz : ‖z-c‖ ≤ d) :
    ‖c‖ ≤ ‖z‖ + d := by
  apply norm_le_center_add (z := c) (c := z)
  simpa only [norm_sub_rev c z] using hz

private lemma pair_norm_le {u v c : ℂ} {d : ℝ}
    (hu : ‖u-c‖ ≤ d) (hv : ‖v-c‖ ≤ d) : ‖u-v‖ ≤ 2*d := by
  calc
    ‖u-v‖ = ‖(u-c) + (c-v)‖ := by congr 1; abel
    _ ≤ ‖u-c‖ + ‖c-v‖ := norm_add_le _ _
    _ ≤ 2*d := by rw [norm_sub_rev c v]; linarith

private def integerBox (B : ℕ) : Finset ℂ := by
  classical
  exact ((Finset.Icc (-(B : ℤ)) (B : ℤ)).product
    (Finset.Icc (-(B : ℤ)) (B : ℤ))).image (fun p => gaussianPoint p.1 p.2)

private lemma mem_integerBox {k : Ground} {B : ℕ} {z : ℂ}
    (hz : Integral k z) (hB : ‖z‖ ≤ (B : ℝ)) : z ∈ integerBox B := by
  classical
  rcases hz with ⟨a,b,rfl,_⟩
  have ha : |(a : ℝ)| ≤ (B : ℝ) :=
    (Complex.abs_re_le_norm (gaussianPoint a b)).trans hB
  have hb : |(b : ℝ)| ≤ (B : ℝ) :=
    (Complex.abs_im_le_norm (gaussianPoint a b)).trans hB
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hA : a ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast ha'.1, by exact_mod_cast ha'.2⟩
  have hB' : b ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨hA,hB'⟩, rfl⟩

private lemma log_nat_eq_twice_log_sqrt (N : ℕ) (hN : 0 < N) :
    Real.log (N : ℝ) = 2 * Real.log (Real.sqrt N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hn
  calc
    Real.log (N : ℝ) = Real.log (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
      congr 1
      nlinarith [Real.sq_sqrt hn.le]
    _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      rw [Real.log_mul hs.ne' hs.ne']; ring

private lemma choose_dimension (α : ℝ) (hα : α < 1) :
    ∃ m : ℕ, 3 ≤ m ∧ 3 < ((m : ℝ)-2)*(1-α) := by
  have hδ : 0 < 1-α := sub_pos.mpr hα
  obtain ⟨m,hm⟩ := exists_nat_gt (3/(1-α)+2)
  have hh : (3 : ℝ) / (1-α) < (m : ℝ)-2 := by linarith
  have hm2 : (2 : ℝ) < m := by
    have hn : 0 ≤ (3 : ℝ)/(1-α) := by positivity
    linarith
  have hm2' : (2 : ℕ) < m := by exact_mod_cast hm2
  exact ⟨m, by omega, (div_lt_iff₀ hδ).mp hh⟩

/-- Lemma 2 of the article: a uniform bound on divisors in a small disk. -/
theorem nearby_divisors {k : Ground} (input : VojtaInputs k)
    {α L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hL : 0 < L) :
    ∃ K : ℕ, ∀ (N : ℕ), 0 < N → ∀ (c : ℂ), ‖c‖ = Real.sqrt N →
      ∀ B : Finset ℂ,
        (∀ z ∈ B, IntegralDivides k N z ∧ ‖z-c‖ ≤ L*(Real.sqrt N)^α) →
        B.card ≤ K := by
  classical
  obtain ⟨m,hm,hgain⟩ := choose_dimension α hα1
  obtain ⟨H,hV⟩ := input m hm
  obtain ⟨F,C,hF,hV⟩ := hV 1 zero_lt_one
  let δ : ℝ := 1-α
  let g : ℝ := ((m : ℝ)-2)*δ-3
  let D : ℝ := ((m : ℝ)-2) *
      (Real.log 2 + Real.log (2*L) + H.Cexceptional) +
      H.Ccanonical + Real.log 2 + H.Chyperplane + C
  have hδ : 0 < δ := sub_pos.mpr hα1
  have hg : 0 < g := sub_pos.mpr hgain
  have hmreal : (0 : ℝ) ≤ (m : ℝ)-2 := by
    have hh : (2 : ℕ) ≤ m := by omega
    have hh' : (2 : ℝ) ≤ m := by exact_mod_cast hh
    linarith
  let t : ℝ := |Real.log (2*L)|/δ + |D|/g + 1
  let T : ℝ := Real.exp t
  have hT : 0 < T := Real.exp_pos _
  have hlogT : Real.log T = t := Real.log_exp _
  have ht1 : Real.log (2*L)/δ < t := by
    have h₀ := div_le_div_of_nonneg_right (le_abs_self (Real.log (2*L))) hδ.le
    have h₁ : 0 ≤ |D|/g := by positivity
    dsimp [t]
    linarith
  have ht2 : D/g < t := by
    have h₀ := div_le_div_of_nonneg_right (le_abs_self D) hg.le
    have h₁ : 0 ≤ |Real.log (2*L)|/δ := by positivity
    dsimp [t]
    linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (T+L*T^α)
  refine ⟨max (integerBox M).card (F * vandermonde m).totalDegree, ?_⟩
  intro N hN c hc B hB
  let R : ℝ := Real.sqrt N
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : 0 < R := Real.sqrt_pos.2 hNreal
  by_cases hRT : R < T
  · apply le_trans _ (le_max_left _ _)
    apply Finset.card_le_card
    intro z hz
    have hpow : R^α ≤ T^α := Real.rpow_le_rpow hR.le hRT.le hα.le
    apply mem_integerBox (hB z hz).1.1
    have hz' := norm_le_center_add (hB z hz).2
    rw [hc] at hz'
    have hh := mul_le_mul_of_nonneg_left hpow hL.le
    linarith
  · apply le_trans _ (le_max_right _ _)
    by_contra! hcard
    have htr : t ≤ Real.log R := by
      rw [← hlogT]
      exact Real.log_le_log hT (le_of_not_gt hRT)
    have hsmallLog : Real.log (2*L) < δ * Real.log R := by
      have hh := (div_lt_iff₀ hδ).mp (ht1.trans_le htr)
      simpa [mul_comm] using hh
    have hlarge : D < g * Real.log R := by
      have hh := (div_lt_iff₀ hg).mp (ht2.trans_le htr)
      simpa [mul_comm] using hh
    let U : ℝ := 2*L*R^α
    have hU : 0 < U := by dsimp [U]; positivity
    have hlogU : Real.log U = Real.log (2*L) + α*Real.log R := by
      dsimp [U]
      rw [Real.log_mul (by positivity : (2*L : ℝ) ≠ 0)
        (Real.rpow_pos_of_pos hR α).ne', Real.log_rpow hR]
    have hUR : U ≤ R := by
      apply (Real.log_le_log_iff hU hR).mp
      rw [hlogU]
      dsimp [δ] at hsmallLog
      linarith [show (1-α)*Real.log R = Real.log R - α*Real.log R by ring]
    obtain ⟨z,hzB,hzinj,hzF⟩ := exists_distinct_off_exception F hF B hcard
    have hgood : GoodTuple k m N z :=
      ⟨hzinj, fun j => divides_ne_zero hN (hB (z j) (hzB j)).1,
        fun j => (hB (z j) (hzB j)).1⟩
    let i : Fin m := ⟨0, by omega⟩
    have hzlower : R/2 ≤ ‖z i‖ := by
      have hh := center_norm_le (hB (z i) (hzB i)).2
      rw [hc] at hh
      change 2*L*R^α ≤ R at hUR
      linarith
    have hzi : 0 < ‖z i‖ := (by positivity : 0 < R/2).trans_le hzlower
    have hzupper (j : Fin m) : ‖z j‖ ≤ 2*R := by
      have hh := norm_le_center_add (hB (z j) (hzB j)).2
      rw [hc] at hh
      change 2*L*R^α ≤ R at hUR
      linarith
    have hpair (j : Fin m) : ‖z j-z i‖ ≤ U := by
      simpa [U, mul_assoc] using
        pair_norm_le (hB (z j) (hzB j)).2 (hB (z i) (hzB i)).2
    have hlogz := Real.log_le_log (by positivity : 0 < R/2) hzlower
    rw [Real.log_div hR.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlogz
    have he := H.arch_exceptional hgood i hU hpair
    rw [hlogU] at he
    have he' : δ*Real.log R -
        (Real.log 2 + Real.log (2*L) + H.Cexceptional) ≤ H.hE z := by
      dsimp [δ]
      linarith [show (1-α)*Real.log R = Real.log R - α*Real.log R by ring]
    have hA := H.integral_hyperplane hgood (by positivity : 0 < 2*R) hzupper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hR.ne'] at hA
    have hK := H.log_canonical hgood
    have hrad := (truncated_boundary H hN hgood).trans (log_radical_le N hN)
    have hlogN : Real.log (N : ℝ) = 2*Real.log R :=
      log_nat_eq_twice_log_sqrt N hN
    rw [hlogN] at hrad
    have hvo := hV N z hN hgood hzF
    simp only [one_mul] at hvo
    have hE := mul_le_mul_of_nonneg_left he' hmreal
    have hfinal : g*Real.log R ≤ D := by
      dsimp [g,D]
      linarith [hE, hK, hrad, hA, hvo,
        show (((m : ℝ)-2)*δ-3)*Real.log R =
          ((m : ℝ)-2)*(δ*Real.log R)-3*Real.log R by ring,
        show ((m : ℝ)-2) *
            (δ*Real.log R - (Real.log 2 + Real.log (2*L) + H.Cexceptional)) =
          ((m : ℝ)-2)*(δ*Real.log R) -
            ((m : ℝ)-2)*(Real.log 2 + Real.log (2*L) + H.Cexceptional) by ring]
    exact (not_le_of_gt hlarge) hfinal

end Bounds

section Applications

def OnCircle (N : ℕ) (p : ℤ × ℤ) : Prop :=
  p.1^2 + p.2^2 = (N : ℤ)

def asComplex (p : ℤ × ℤ) : ℂ := gaussianPoint p.1 p.2

private def latticeEmbedding : (ℤ × ℤ) ↪ ℂ where
  toFun := asComplex
  inj' := by
    intro p q h
    apply Prod.ext
    · have hh := congrArg Complex.re h
      change (p.1 : ℝ) = (q.1 : ℝ) at hh
      exact_mod_cast hh
    · have hh := congrArg Complex.im h
      change (p.2 : ℝ) = (q.2 : ℝ) at hh
      exact_mod_cast hh

private def natEmbedding : ℕ ↪ ℂ where
  toFun := fun n => (n : ℂ)
  inj' := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact_mod_cast h

private lemma gaussian_norm_sq (a b : ℤ) :
    ‖gaussianPoint a b‖^2 = (a : ℝ)^2 + (b : ℝ)^2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, gaussianPoint, pow_two]

private lemma circle_norm {N : ℕ} (p : ℤ × ℤ) (hp : OnCircle N p) :
    ‖asComplex p‖ = Real.sqrt N := by
  have hh : (p.1 : ℝ)^2 + (p.2 : ℝ)^2 = (N : ℝ) := by
    unfold OnCircle at hp
    exact_mod_cast hp
  have hs : ‖asComplex p‖^2 = (N : ℝ) := by
    simpa [asComplex, gaussian_norm_sq] using hh
  have hR := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hprod : (‖asComplex p‖ - Real.sqrt (N : ℝ)) *
      (‖asComplex p‖ + Real.sqrt (N : ℝ)) = 0 := by
    nlinarith only [hs, hR]
  rcases mul_eq_zero.mp hprod with hd | ha
  · exact sub_eq_zero.mp hd
  · linarith [norm_nonneg (asComplex p), Real.sqrt_nonneg (N : ℝ)]

private lemma circle_is_divisor {N : ℕ} {p : ℤ × ℤ}
    (hp : OnCircle N p) : IntegralDivides .gaussian N (asComplex p) := by
  have hh : (p.1 : ℝ)^2 + (p.2 : ℝ)^2 = (N : ℝ) := by
    unfold OnCircle at hp
    exact_mod_cast hp
  refine ⟨⟨p.1,p.2,rfl,by intro h; cases h⟩, gaussianPoint p.1 (-p.2),
    ⟨p.1,-p.2,rfl,by intro h; cases h⟩, ?_⟩
  apply Complex.ext
  · simpa [asComplex, gaussianPoint, Complex.mul_re, pow_two] using hh
  · simp [asComplex, gaussianPoint, Complex.mul_im, mul_comm]

private lemma nat_is_divisor {N d : ℕ} (hd : d ∣ N) :
    IntegralDivides .rational N (d : ℂ) := by
  rcases hd with ⟨e, he⟩
  have hcoord (n : ℕ) : (n : ℂ) = gaussianPoint (n : ℤ) 0 := by
    apply Complex.ext <;> simp [gaussianPoint]
  refine ⟨⟨d,0,hcoord d,by simp⟩, (e : ℂ),
    ⟨e,0,hcoord e,by simp⟩, ?_⟩
  exact_mod_cast he.symm

private lemma sqrt_rpow_twice (N : ℕ) (η : ℝ) :
    (Real.sqrt (N : ℝ))^(2*η) = (N : ℝ)^η := by
  rw [Real.rpow_mul (Real.sqrt_nonneg _) 2 η, Real.rpow_two,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)]

/-- Conjecture II, in a cardinality formulation quantifying over finite
collections. Equivalently, there are at most K such divisors. -/
theorem ruzsa (input : VojtaInputs .rational) {η : ℝ}
    (hη : 0 < η) (hη' : η < 1/2) :
    ∃ K : ℕ, ∀ (N : ℕ), 0 < N → ∀ S : Finset ℕ,
      (∀ d ∈ S, 0 < d ∧ d ∣ N ∧ |(d : ℝ)-Real.sqrt N| < (N : ℝ)^η) →
      S.card ≤ K := by
  obtain ⟨K,hK⟩ := nearby_divisors input
    (α := 2*η) (L := 1) (by linarith) (by linarith) zero_lt_one
  refine ⟨K, ?_⟩
  intro N hN S hS
  let c : ℂ := ((Real.sqrt (N : ℝ)) : ℂ)
  have hc : ‖c‖ = Real.sqrt N := by
    simp [c, abs_of_nonneg (Real.sqrt_nonneg (N : ℝ))]
  rw [← Finset.card_map natEmbedding]
  apply hK N hN c hc
  intro z hz
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hz
  refine ⟨nat_is_divisor (hS d hd).2.1, ?_⟩
  have hdiff : natEmbedding d - c =
      (((d : ℝ)-Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
    simp [natEmbedding, c]
  rw [hdiff, Complex.norm_real, one_mul, sqrt_rpow_twice]
  exact (hS d hd).2.2.le

/-- The stronger disk formulation of the circle conclusion. -/
theorem circle_disks (input : VojtaInputs .gaussian)
    {α L : ℝ} (hα : 0 < α) (hα' : α < 1) (hL : 0 < L) :
    ∃ K : ℕ, ∀ (N : ℕ), 0 < N → ∀ c : ℂ, ‖c‖ = Real.sqrt N →
      ∀ S : Finset (ℤ × ℤ),
        (∀ p ∈ S, OnCircle N p ∧ ‖asComplex p-c‖ ≤ L*(Real.sqrt N)^α) →
        S.card ≤ K := by
  obtain ⟨K,hK⟩ := nearby_divisors input hα hα' hL
  refine ⟨K, ?_⟩
  intro N hN c hc S hS
  rw [← Finset.card_map latticeEmbedding]
  apply hK N hN c hc
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz
  exact ⟨circle_is_divisor (hS p hp).1, (hS p hp).2⟩

/-- Theorem 1(i): a short arc is supplied by its endpoint and its chord
bound. This is weaker geometry than an arc hypothesis: any collection
meeting the chord bound is allowed. -/
theorem circle_short_arcs (input : VojtaInputs .gaussian)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K : ℕ, ∀ (N : ℕ), 0 < N → ∀ c : ℂ, ‖c‖ = Real.sqrt N →
      ∀ S : Finset (ℤ × ℤ),
        (∀ p ∈ S, OnCircle N p ∧
          ‖asComplex p-c‖ ≤ (Real.sqrt N)^(1-ε)) →
        S.card ≤ K := by
  obtain ⟨K,hK⟩ := circle_disks input (α := 1-ε) (L := 1)
    (by linarith) (by linarith) zero_lt_one
  exact ⟨K, by simpa only [one_mul] using hK⟩

private lemma band_chord_right {N : ℕ} {p : ℤ × ℤ}
    (hp : OnCircle N p) (hx : 0 ≤ p.1) :
    ‖asComplex p - ((Real.sqrt (N : ℝ) : ℝ) : ℂ)‖ ≤ 2*|(p.2 : ℝ)| := by
  let R := Real.sqrt (N : ℝ)
  let x : ℝ := p.1
  let y : ℝ := p.2
  have hx' : 0 ≤ x := by
    change (0 : ℝ) ≤ (p.1 : ℝ)
    exact_mod_cast hx
  have hn : ‖asComplex p‖ = R := circle_norm p hp
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hxy : R^2 = x^2+y^2 := by
    rw [← hn]
    exact gaussian_norm_sq p.1 p.2
  have hxR : x ≤ R := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+R by linarith),
      sq_nonneg y]
  have hRx : R ≤ x+|y| := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h)
      (show 0 < R+(x+|y|) by linarith [abs_nonneg y]),
      mul_nonneg hx' (abs_nonneg y), sq_abs y]
  have hc : |x-R| ≤ |y| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxR)]
    linarith
  have hre : asComplex p - (R : ℂ) = ((x-R : ℝ) : ℂ)+(y : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [asComplex, gaussianPoint, x, y, Complex.mul_re, Complex.mul_im]
  change ‖asComplex p - (R : ℂ)‖ ≤ 2*|y|
  rw [hre]
  calc
    ‖((x-R : ℝ) : ℂ)+(y : ℂ)*Complex.I‖ ≤
        ‖((x-R : ℝ) : ℂ)‖ + ‖(y : ℂ)*Complex.I‖ := norm_add_le _ _
    _ = |x-R| + |y| := by
      rw [Complex.norm_real]
      simp
    _ ≤ 2*|y| := by linarith

private def reflectEmbedding : (ℤ × ℤ) ↪ (ℤ × ℤ) where
  toFun p := (-p.1,p.2)
  inj' := by
    intro p q h
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h
      change -p.1 = -q.1 at h₁
      linarith
    · have h₂ := congrArg (fun t : ℤ × ℤ => t.2) h
      exact h₂

/-- Conjecture I in the article's axis formulation, including both signs
of the first coordinate. -/
theorem cilleruelo_granville_axis (input : VojtaInputs .gaussian)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) :
    ∃ K : ℕ, ∀ (N : ℕ), 0 < N → ∀ S : Finset (ℤ × ℤ),
      (∀ p ∈ S, OnCircle N p ∧ |(p.2 : ℝ)| < (N : ℝ)^η) →
      S.card ≤ K := by
  classical
  obtain ⟨K,hK⟩ := circle_disks input (α := 2*η) (L := 2)
    (by linarith) (by linarith) (by norm_num)
  refine ⟨K+K, ?_⟩
  intro N hN S hS
  let c : ℂ := ((Real.sqrt (N : ℝ)) : ℂ)
  have hc : ‖c‖ = Real.sqrt N := by
    simp [c, abs_of_nonneg (Real.sqrt_nonneg (N : ℝ))]
  let right := S.filter (fun p => 0 ≤ p.1)
  let left := S.filter (fun p => ¬ 0 ≤ p.1)
  have hcount : right.card + left.card = S.card := by
    exact Finset.card_filter_add_card_filter_not (s := S) (fun p => 0 ≤ p.1)
  have disk_of_band (p : ℤ × ℤ) (hp : OnCircle N p) (hx : 0 ≤ p.1)
      (hy : |(p.2 : ℝ)| < (N : ℝ)^η) :
      ‖asComplex p-c‖ ≤ 2*(Real.sqrt N)^(2*η) := by
    rw [sqrt_rpow_twice]
    exact (band_chord_right hp hx).trans (by linarith)
  have hr : right.card ≤ K := by
    apply hK N hN c hc
    intro p hp
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hp
    exact ⟨(hS p hs).1, disk_of_band p (hS p hs).1 hx (hS p hs).2⟩
  have hl : left.card ≤ K := by
    rw [← Finset.card_map reflectEmbedding]
    apply hK N hN c hc
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hq
    have hqcircle : OnCircle N (reflectEmbedding q) := by
      change (-q.1)^2+q.2^2 = (N : ℤ)
      simpa only [neg_sq] using (hS q hs).1
    have hpos : 0 ≤ (reflectEmbedding q).1 := by
      change 0 ≤ -q.1
      omega
    exact ⟨hqcircle, disk_of_band _ hqcircle hpos (hS q hs).2⟩
  omega


/-- Turn a bound on finite collections into a bound on an actual finite set. -/
private lemma encard_of_finset_bound {β : Type*} {T : Set β}
    (hT : T.Finite) (K : ℕ)
    (h : ∀ S : Finset β, (∀ x ∈ S, x ∈ T) → S.card ≤ K) :
    T.encard ≤ (K : ℕ∞) := by
  classical
  have hb : hT.toFinset.card ≤ K := h _ (fun x hx => hT.mem_toFinset.mp hx)
  calc
    T.encard = (hT.toFinset : Set β).encard :=
      congrArg Set.encard hT.coe_toFinset.symm
    _ = (hT.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (K : ℕ∞) := by exact_mod_cast hb

def RuzsaSet (N : ℕ) (η : ℝ) : Set ℕ :=
  {d | 0 < d ∧ d ∣ N ∧ |(d : ℝ)-Real.sqrt N| < (N : ℝ)^η}

def AxisSet (N : ℕ) (η : ℝ) : Set (ℤ × ℤ) :=
  {p | OnCircle N p ∧ |(p.2 : ℝ)| < (N : ℝ)^η}

/-- Conjecture II stated directly as a uniform bound on a set cardinality. -/
theorem ruzsa_encard (input : VojtaInputs .rational) {η : ℝ}
    (hη : 0 < η) (hη' : η < 1/2) :
    ∃ K : ℕ, ∀ (N : ℕ), 0 < N → (RuzsaSet N η).encard ≤ (K : ℕ∞) := by
  obtain ⟨K,hK⟩ := ruzsa input hη hη'
  refine ⟨K, ?_⟩
  intro N hN
  have hfin : (RuzsaSet N η).Finite := by
    apply (Finset.range (N+1)).finite_toSet.subset
    intro d hd
    have h : d ≤ N := Nat.le_of_dvd hN hd.2.1
    exact Finset.mem_range.mpr (by omega)
  exact encard_of_finset_bound hfin K (hK N hN)

/-- Conjecture I stated directly as a uniform bound on a set cardinality. -/
theorem cilleruelo_granville_axis_encard (input : VojtaInputs .gaussian)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) :
    ∃ K : ℕ, ∀ (N : ℕ), 0 < N → (AxisSet N η).encard ≤ (K : ℕ∞) := by
  obtain ⟨K,hK⟩ := cilleruelo_granville_axis input hη hη'
  refine ⟨K, ?_⟩
  intro N hN
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.sqrt (N : ℝ))
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hfin : (AxisSet N η).Finite := by
    apply (I.product I).finite_toSet.subset
    intro p hp
    have hn := circle_norm p hp.1
    have hx : |(p.1 : ℝ)| ≤ (B : ℝ) :=
      (Complex.abs_re_le_norm (asComplex p)).trans (hn.trans_le hB.le)
    have hy : |(p.2 : ℝ)| ≤ (B : ℝ) :=
      (Complex.abs_im_le_norm (asComplex p)).trans (hn.trans_le hB.le)
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    have hi : p.1 ∈ I := Finset.mem_Icc.mpr
      ⟨by exact_mod_cast hx'.1, by exact_mod_cast hx'.2⟩
    have hj : p.2 ∈ I := Finset.mem_Icc.mpr
      ⟨by exact_mod_cast hy'.1, by exact_mod_cast hy'.2⟩
    exact Finset.mem_product.mpr ⟨hi,hj⟩
  exact encard_of_finset_bound hfin K (hK N hN)

end Applications

end ShortArcsVojta

