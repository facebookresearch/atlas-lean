/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChenSteinConditionalMeans
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.ENNReal.ENatENNReal
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability of no occurrence for dependent indicators

For the single event that the count is zero, the Stein equation has a nonnegative solution
bounded by the exact factor $(1-e^{-\lambda})/\lambda$. Remove each indicator's neighborhood
before conditioning, keeping its two local errors separate. All error sums are extended
nonnegative reals: the first inequality requires no finiteness hypothesis on those sums.

Source: R. Arratia, L. Goldstein and L. Gordon (1989), Theorem 1, second part
(not read; unverified). Proof derived here.
-/

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
@[expose] public section
open MeasureTheory ProbabilityTheory ProbabilityTheory.ChenStein
open scoped ENNReal NNReal
variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I]

/-- **Sum of the means.** `λ = ∑_α p_α` as a real number: the `ENNReal.toReal` of the sum, so `0`
when the sum is infinite. In the dependent Bernoulli setting the sum is finite. -/
noncomputable def lam (P : Measure Ω) (X : I → Ω → ℕ) : ℝ :=
  (∑' a, pr P X a).toReal

/-- `W = ∑_α X_α`, pointwise, as a function `Ω → ℕ∞`. It is a random element of `ℕ∞` when it is
measurable, for example when every `X_α` is, as in the dependent Bernoulli setting. -/
noncomputable def W (X : I → Ω → ℕ) (ω : Ω) : ℕ∞ :=
  ∑' a, (X a ω : ℕ∞)

/-- `b₁ = ∑_α ∑_{β ∈ B_α} p_α p_β`. -/
noncomputable def b₁ (P : Measure Ω) (X : I → Ω → ℕ) (B : I → Set I) : ℝ≥0∞ :=
  ∑' a, ∑' b : B a, pr P X a * pr P X b

/-- `b₂ = ∑_α ∑_{β ∈ B_α, β ≠ α} E(X_α X_β)`, each term the lower Lebesgue integral of
`X_α X_β`, which is its expectation when the `X_α` are measurable, as in the dependent Bernoulli
setting. -/
noncomputable def b₂ (P : Measure Ω) (X : I → Ω → ℕ) (B : I → Set I) : ℝ≥0∞ :=
  ∑' a, ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P

end

namespace ZeroOccurrence
open MeasureTheory ProbabilityTheory ProbabilityTheory.ChenStein Filter Finset
open scoped ENNReal NNReal Topology

-- Integrating the derivative of tʲ exp(−zt) gives the Stein equation for zero occurrences
-- without any estimate for a general bounded test function.
private noncomputable def K (z : ℝ) (j : ℕ) := ∫ t : ℝ in 0..1, t ^ j * Real.exp (-z * t)

private noncomputable def factor (z : ℝ) := (1 - Real.exp (-z)) / z

private lemma identity (z : ℝ) (j : ℕ) :
    z * K z j - (j : ℝ) * K z (j - 1) = (if j = 0 then 1 else 0) - Real.exp (-z) := by
  have der (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ j * Real.exp (-z * t))
      ((j : ℝ) * (t ^ (j - 1) * Real.exp (-z * t)) - z * (t ^ j * Real.exp (-z * t))) t := by
    convert (hasDerivAt_pow j t).mul
      ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-z)))
      using 1 <;> first | rfl | (simp only [Function.comp_apply, id_eq]; ring)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => der t)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at ft
  unfold K; cases j <;> simp at ft ⊢ <;> linarith

private lemma K_bounds {z : ℝ} (hz : 0 < z) (j : ℕ) : 0 ≤ K z j ∧ K z j ≤ factor z := by
  have first := identity z 0
  have eq : K z 0 = factor z := by
    apply (eq_div_iff hz.ne').2
    simp only [Nat.cast_zero, zero_mul, sub_zero, ite_true] at first; linarith
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one; intro t ht
    exact mul_nonneg (pow_nonneg ht.1 _) (Real.exp_pos _).le
  · rw [← eq]; apply intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht; simp only [pow_zero, one_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ ht.1 ht.2)

private lemma factor_lt {z : ℝ} (hz : 0 < z) : 0 < factor z ∧ factor z < min 1 z⁻¹ := by
  unfold factor; constructor
  · exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) hz
  · refine lt_min ((div_lt_one hz).mpr ?_) ?_
    · have h := Real.add_one_lt_exp (neg_ne_zero.mpr hz.ne'); linarith
    · rw [← one_div]; exact div_lt_div_of_pos_right (by have := Real.exp_pos (-z); linarith) hz

variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I]

private noncomputable abbrev V (X : I → Ω → ℕ) (B : I → Set I) (a : I) (ω : Ω) :=
  ∑' j : ((B a)ᶜ : Set I), (X j ω : ℕ∞)

private lemma measurable_sum {X : I → Ω → ℕ} (hx : ∀ a, Measurable (X a)) : Measurable (W X) := by
  let : PolishSpace ℕ∞ := ENat.isClosedEmbedding_toENNReal.polishSpace
  let : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  exact Measurable.tsum fun a => (measurable_of_countable (fun v : ℕ => (v : ℕ∞))).comp (hx a)

omit [Countable I] in
private lemma prob_hit {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I}
    (hX : BernoulliSetting P X B) (a : I) : P {ω | X a ω ≠ 0} = pr P X a := by
  classical
  have eq : (fun ω => (X a ω : ℝ≥0∞)) = {ω | X a ω ≠ 0}.indicator 1 := by
    funext ω; by_cases z : X a ω = 0
    · simp [z]
    · have one : X a ω = 1 := by have := hX.le_one a ω; omega
      simp [one]
  rw [pr, eq, lintegral_indicator_one]; exact ((hX.measurable a) (measurableSet_singleton 0)).compl

private lemma finite_hits {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I}
    (hX : BernoulliSetting P X B) :
    ∀ᵐ ω ∂P, ∃ F : Finset I, ∀ a ∉ F, X a ω = 0 := by
  classical
  have fin := ae_finite_setOfPred_mem (μ := P) (s := fun a => {ω | X a ω ≠ 0})
    (by simp_rw [prob_hit hX]; exact hX.sum_ne_top)
  filter_upwards [fin] with ω h; exact ⟨h.toFinset, fun a ha => by simpa using ha⟩

-- The same finite sum describes the extended count and all its real - valued integrands.

omit [Countable I] in
private lemma finite_count {x : I → ℕ} {F : Finset I} (fin : ∀ a ∉ F, x a = 0) :
    (∑' a, (x a : ℕ∞)) = ((∑ a ∈ F, x a : ℕ) : ℕ∞) := by
  rw [tsum_eq_sum (s := F) (fun a ha => by rw [fin a ha]; rfl), Nat.cast_sum]

omit [Countable I] in
private lemma count_local {x : I → ℕ} {F : Finset I} (fin : ∀ a ∉ F, x a = 0) (J : Set I) :
    letI := Classical.decPred (· ∈ J)
    (∑' i : J, (x i : ℕ∞)) = ((∑ i ∈ F with i ∈ J, x i : ℕ) : ℕ∞) := by
  classical
  rw [_root_.tsum_subtype J (fun a => (x a : ℕ∞)),
    tsum_eq_sum (s := F) (fun a ha => by simp [Set.indicator_apply, fin a ha])]
  simp [sum_filter, Set.indicator_apply, Nat.cast_sum]

omit [Countable I] in
private lemma local_bounds {z : ℝ} (hz : 0 < z) {x : I → ℕ} (bit : ∀ i, x i ≤ 1)
    (F : Finset I) (fin : ∀ a ∉ F, x a = 0) (a : I) (J : Set I) (ha : a ∈ J) :
    let n := (∑' i, (x i : ℕ∞)).toNat
    let v := (∑' i : (Jᶜ : Set I), (x i : ℕ∞)).toNat
    ‖K z n - K z v‖ₑ ≤ (∑' i : J, (x i : ℝ≥0∞)) * ENNReal.ofReal (factor z) ∧
      ‖(x a : ℝ) * (K z (n - 1) - K z v)‖ₑ ≤
        (∑' i : (J \ {a} : Set I), (x a : ℝ≥0∞) * (x i : ℝ≥0∞)) * ENNReal.ofReal (factor z) := by
  classical
  intro n v
  have valn : n = ∑ i ∈ F, x i := by dsimp only [n]; rw [finite_count fin, ENat.toNat_natCast]
  have valv : v = ∑ i ∈ F with i ∉ J, x i := by
    dsimp only [v]; rw [count_local fin (Jᶜ : Set I), ENat.toNat_natCast]
    simp only [Set.mem_compl_iff]
  have split := F.sum_filter_add_sum_filter_not (· ∈ J) x
  have dif (i j) : ‖K z i - K z j‖ₑ ≤ ENNReal.ofReal (factor z) := by
    rw [Real.eNorm_eq_ofReal_abs]; apply ENNReal.ofReal_le_ofReal; rw [abs_le]
    have h1 := K_bounds hz i; have h2 := K_bounds hz j; constructor <;> linarith
  constructor
  · by_cases ex : ∃ j ∈ J, x j ≠ 0
    · obtain ⟨j, hj, nz⟩ := ex; have one : x j = 1 := by have := bit j; omega
      have bl := le_tsum (f := fun i : J => (x i : ℝ≥0∞)) ⟨j, hj⟩
      simp only [one, Nat.cast_one] at bl; exact (dif n v).trans (le_mul_of_one_le_left' bl)
    · push Not at ex
      have zero : ∑ i ∈ F with i ∈ J, x i = 0 := sum_eq_zero fun i hi => ex i (mem_filter.mp hi).2
      have e : n = v := by omega
      simp [e]
  · by_cases az : x a = 0
    · simp [az]
    have ao : x a = 1 := by have := bit a; omega
    by_cases ex : ∃ j ∈ J \ {a}, x j ≠ 0
    · obtain ⟨j, hj, nz⟩ := ex; have one : x j = 1 := by have := bit j; omega
      have bl := le_tsum (f := fun i : (J \ {a} : Set I) => (x a : ℝ≥0∞) * (x i : ℝ≥0∞)) ⟨j, hj⟩
      simp only [ao, one, Nat.cast_one, one_mul] at bl
      simp only [ao, Nat.cast_one, one_mul]; exact (dif (n - 1) v).trans (le_mul_of_one_le_left' bl)
    · push Not at ex
      have val : ∑ i ∈ F with i ∈ J, x i = 1 := by
        rw [sum_eq_single a, ao]
        · intro i hi ne; exact ex _ ⟨(mem_filter.mp hi).2, ne⟩
        · intro no; by_contra nz
          exact no (mem_filter.mpr ⟨by by_contra af; exact nz (fin a af), ha⟩)
      have e : n - 1 = v := by omega
      simp [e]

section Estimate
variable (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℕ) (B : I → Set I)
    (hX : BernoulliSetting P X B)

include hX in
omit [Countable I] [IsProbabilityMeasure P] in
private lemma intensity_pos : 0 < lam P X := by
  obtain ⟨a⟩ := hX.nonempty
  exact ENNReal.toReal_pos ((hX.pos a).trans_le (le_tsum (f := pr P X) a)).ne' hX.sum_ne_top

private noncomputable abbrev prob (a : I) := (pr P X a).toReal

private noncomputable abbrev cnt (ω : Ω) := (W X ω).toNat

private noncomputable abbrev Fwd (ω : Ω) := K (lam P X) (cnt X ω)

private noncomputable abbrev Back (ω : Ω) := K (lam P X) (cnt X ω - 1)

private noncomputable abbrev remote (a : I) (ω : Ω) := K (lam P X) (V X B a ω).toNat

private noncomputable abbrev err (a : I) := prob P X a * (∫ ω, Fwd P X ω ∂P) -
  ∫ ω, (X a ω : ℝ) * Back P X ω ∂P

include hX

omit [Countable I] in
private lemma kernel_int (n : Ω → ℕ) (hn : Measurable n) :
    Integrable (fun ω => K (lam P X) (n ω)) P := by
  apply Integrable.of_bound (((measurable_of_countable (K (lam P X))).comp hn).aestronglyMeasurable)
    (factor (lam P X))
  apply Eventually.of_forall; intro ω
  have b := K_bounds (intensity_pos P X B hX) (n ω)
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg b.1] using b.2

omit [IsProbabilityMeasure P] in
private lemma cnt_meas : Measurable (cnt X) :=
  (measurable_of_countable ENat.toNat).comp (measurable_sum hX.measurable)

omit [Countable I] in
private lemma X_int (a : I) : Integrable (fun ω => (X a ω : ℝ)) P := by
  apply Integrable.of_bound
    ((measurable_of_countable _).comp (hX.measurable a)).aestronglyMeasurable 1
  exact Eventually.of_forall fun ω => by
    change ‖(X a ω : ℝ)‖ ≤ 1; rw [Real.norm_natCast]; exact_mod_cast hX.le_one a ω

omit [Countable I] in
private lemma X_mean (a : I) : ∫ ω, (X a ω : ℝ) ∂P = prob P X a := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (X_int P X B hX a).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, prob, pr]

omit [Countable I] [IsProbabilityMeasure P] in
private lemma mul_kernel_int {f : Ω → ℝ} (hf : Integrable f P) (n : Ω → ℕ) (hn : Measurable n) :
    Integrable (fun ω => f ω * K (lam P X) (n ω)) P := by
  apply hf.mul_bdd (c := factor (lam P X))
    (((measurable_of_countable (K (lam P X))).comp hn).aestronglyMeasurable)
  apply Eventually.of_forall; intro ω
  have v := K_bounds (intensity_pos P X B hX) (n ω)
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg v.1] using v.2

private lemma error_sum : HasSum (err P X) (P.real {ω | W X ω = 0} - Real.exp (-lam P X)) := by
  classical
  let p := prob P X
  let z := lam P X
  let C := factor z
  have hz : 0 < z := intensity_pos P X B hX
  -- Finite total intensity justifies summing the expectations of the score terms.
  have sum_p : (∑' a, p a) = z :=
    (ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hX.sum_ne_top)).symm
  have hp : HasSum p z := by rw [← sum_p]; exact (ENNReal.summable_toReal hX.sum_ne_top).hasSum
  have hcnt := cnt_meas P X B hX
  have hback : Measurable fun ω => cnt X ω - 1 :=
    (measurable_of_countable (fun n : ℕ => n - 1)).comp hcnt
  let f (a : I) (ω : Ω) := (X a ω : ℝ) * Back P X ω
  have fint (a) : Integrable (f a) P := mul_kernel_int P X B hX (X_int P X B hX a) _ hback
  have normSum : Summable fun a => ∫ ω, ‖f a ω‖ ∂P := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      (hp.summable.mul_right C)
    intro a
    rw [show p a * C = ∫ ω, (X a ω : ℝ) * C ∂P by rw [integral_mul_const, X_mean P X B hX]]
    apply integral_mono (fint a).norm ((X_int P X B hX a).mul_const _)
    intro ω; have b := K_bounds hz (cnt X ω - 1)
    change ‖(X a ω : ℝ) * K z _‖ ≤ _
    rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg b.1]
    exact mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg _)
  have series := (hp.mul_right (∫ ω, Fwd P X ω ∂P)).sub
    (hasSum_integral_of_summable_integral_norm fint normSum)
  have forward := kernel_int P X B hX _ hcnt
  have event : MeasurableSet {ω | W X ω = 0} :=
    (measurable_sum hX.measurable) (measurableSet_singleton 0)
  suffices id : z * (∫ ω, Fwd P X ω ∂P) - (∫ ω, ∑' a, f a ω ∂P) =
      P.real {ω | W X ω = 0} - Real.exp (-z) by rw [← id]; exact series
  let E := {ω | W X ω = 0}.indicator (fun _ => (1 : ℝ))
  have point : (fun ω => ∑' a, f a ω) =ᵐ[P] fun ω => z * Fwd P X ω - (E ω - Real.exp (-z)) := by
    filter_upwards [finite_hits hX] with ω ⟨F, fin⟩
    have val : W X ω = ((∑ a ∈ F, X a ω : ℕ) : ℕ∞) := finite_count fin
    have vn : cnt X ω = ∑ a ∈ F, X a ω := by rw [cnt, val, ENat.toNat_natCast]
    have sf : (∑' a, f a ω) = (cnt X ω : ℝ) * Back P X ω := by
      rw [tsum_eq_sum (s := F) (fun a ha => by simp [f, fin a ha]),
        vn, Nat.cast_sum, Finset.sum_mul]
    rw [sf]; change (cnt X ω : ℝ) * K z (cnt X ω - 1) = z * K z (cnt X ω) - _
    have ind : E ω = (if cnt X ω = 0 then 1 else 0) := by
      dsimp only [E]; rw [Set.indicator_apply]
      by_cases zero : cnt X ω = 0
      · have eq : W X ω = 0 := by rw [val]; exact_mod_cast (vn.symm.trans zero)
        simp [eq, zero]
      · have ne : W X ω ≠ 0 := fun w => zero (by simp [cnt, w]); simp [ne, zero]
    rw [ind]; linarith only [identity z (cnt X ω)]
  have fi : Integrable (fun ω => z * Fwd P X ω) P := forward.const_mul z
  have ei : Integrable E P := (integrable_const 1).indicator event
  have di : Integrable (fun ω => E ω - Real.exp (-z)) P := ei.sub (integrable_const _)
  rw [integral_congr_ae point, integral_sub fi di, integral_const_mul,
    integral_sub ei (integrable_const _)]
  have eMean : ∫ ω, E ω ∂P = P.real {ω | W X ω = 0} := integral_indicator_one event
  rw [eMean, integral_const]; simp

private noncomputable abbrev localOne (a : I) := ∑' i : B a, pr P X a * pr P X i

private noncomputable abbrev localTwo (a : I) := ∑' i : (B a \ {a} : Set I),
  ∫⁻ ω, (X a ω * X i ω : ℝ≥0∞) ∂P

private noncomputable abbrev centered (a : I) (ω : Ω) := (X a ω : ℝ) - prob P X a

private noncomputable abbrev localThree (a : I) := ∫⁻ ω,
  ‖P[centered P X a | outsideSumSigma X B a] ω‖ₑ ∂P

private lemma error_bound (a : I) : ‖err P X a‖ₑ ≤
    (localOne P X B a + localTwo P X B a + localThree P X B a) *
      ENNReal.ofReal (factor (lam P X)) := by
  classical
  let z := lam P X
  let c := ENNReal.ofReal (factor z)
  let p := prob P X a
  let g := remote P X B a
  let f := Fwd P X
  let b := Back P X
  let y (ω : Ω) := (X a ω : ℝ)
  have hz : 0 < z := intensity_pos P X B hX
  have vm : Measurable (V X B a) := measurable_sum (fun i : ((B a)ᶜ : Set I) => hX.measurable i)
  have vm' : Measurable[outsideSumSigma X B a] (V X B a) := measurable_iff_comap_le.mpr le_rfl
  have mle : outsideSumSigma X B a ≤ ‹MeasurableSpace Ω› := vm.comap_le
  have hg : StronglyMeasurable[outsideSumSigma X B a] g :=
    ((measurable_of_countable (fun n : ℕ∞ => K z n.toNat)).comp vm').stronglyMeasurable
  have vnat := (measurable_of_countable ENat.toNat).comp vm
  have fInt : Integrable f P := kernel_int P X B hX _ (cnt_meas P X B hX)
  have gInt : Integrable g P := kernel_int P X B hX _ vnat
  have yInt : Integrable y P := X_int P X B hX a
  have yg : Integrable (fun ω => y ω * g ω) P := mul_kernel_int P X B hX yInt _ vnat
  have yb : Integrable (fun ω => y ω * b ω) P := mul_kernel_int P X B hX yInt _
    ((measurable_of_countable (fun n : ℕ => n - 1)).comp (cnt_meas P X B hX))
  have cg : Integrable (centered P X a * g) P := mul_kernel_int P X B hX
    (yInt.sub (integrable_const p) : Integrable (centered P X a) P) _ vnat
  let A := ∫ ω, p * (f ω - g ω) ∂P
  let D := ∫ ω, y ω * (b ω - g ω) ∂P
  let Q := ∫ ω, centered P X a ω * g ω ∂P
  -- A and D are the two within-neighborhood errors. Q is the centered term left
  -- after replacing the count by the number outside the neighborhood.
  have split : err P X a = A - D - Q := by
    have q : Q = (∫ ω, y ω * g ω ∂P) - p * (∫ ω, g ω ∂P) := by
      dsimp only [Q, centered]; simp_rw [sub_mul]
      rw [integral_sub yg (gInt.const_mul _), integral_const_mul]
    have d : D = (∫ ω, y ω * b ω ∂P) - (∫ ω, y ω * g ω ∂P) := by
      dsimp only [D]; simp_rw [mul_sub]; rw [integral_sub yb yg]
    rw [q, d]; dsimp only [A]; rw [integral_const_mul, integral_sub fInt gInt]
    unfold err; dsimp only [y, p, f, b]; ring
  have localEst := (finite_hits hX).mono (fun ω hex => by
    obtain ⟨F, fin⟩ := hex; exact local_bounds hz (fun i => hX.le_one i ω) F fin a (B a) (hX.mem a))
  have aBound : ‖A‖ₑ ≤ localOne P X B a * c := by
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    calc
      _ ≤ ∫⁻ ω, pr P X a * ((∑' j : B a, (X j ω : ℝ≥0∞)) * c) ∂P := by
        apply lintegral_mono_ae; filter_upwards [localEst] with ω h
        rw [eNorm_mul, Real.eNorm_of_nonneg (ENNReal.toReal_nonneg), ENNReal.ofReal_toReal
          (show pr P X a ≠ ⊤ from ne_top_of_tsum_ne_top hX.sum_ne_top a)]
        exact mul_le_mul_right h.1 _
      _ = _ := by
        have meas (i : I) : Measurable fun ω => (X i ω : ℝ≥0∞) :=
          (measurable_of_countable _).comp (hX.measurable i)
        rw [lintegral_const_mul _ ((Measurable.tsum fun j : B a => meas j).mul_const c),
          lintegral_mul_const _ (Measurable.tsum fun j : B a => meas j),
          lintegral_tsum (fun j : B a => (meas j).aemeasurable)]
        rw [localOne, ENNReal.tsum_mul_left, mul_assoc]; rfl
  have dBound : ‖D‖ₑ ≤ localTwo P X B a * c := by
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    calc
      _ ≤ ∫⁻ ω, (∑' i : (B a \ {a} : Set I), (X a ω : ℝ≥0∞) * (X i ω : ℝ≥0∞)) * c ∂P :=
        lintegral_mono_ae (localEst.mono fun ω h => h.2)
      _ = _ := by
        have meas (i : I) : Measurable fun ω => (X i ω : ℝ≥0∞) :=
          (measurable_of_countable _).comp (hX.measurable i)
        let pair (i : (B a \ {a} : Set I)) (ω : Ω) := (X a ω : ℝ≥0∞) * (X i ω : ℝ≥0∞)
        have pm (i) : Measurable (pair i) := (meas a).mul (meas i)
        change (∫⁻ ω, (∑' i, pair i ω) * c ∂P) = (∑' i, ∫⁻ ω, pair i ω ∂P) * c
        rw [lintegral_mul_const c (Measurable.tsum pm),
          lintegral_tsum (fun i => (pm i).aemeasurable)]
  -- The remote factor is measurable for the smaller, outside-count sigma algebra.
  have qBound : ‖Q‖ₑ ≤ localThree P X B a * c := by
    have ce := condExp_mul_of_stronglyMeasurable_right (μ := P) (f := centered P X a) hg cg
      (yInt.sub (integrable_const p))
    have rewriteQ : Q = ∫ ω, P[centered P X a | outsideSumSigma X B a] ω * g ω ∂P :=
      (integral_condExp (μ := P) (f := centered P X a * g) mle).symm.trans (integral_congr_ae ce)
    rw [rewriteQ]; apply (eNorm_integral_le_lintegral_eNorm _).trans
    have gb (ω) : ‖g ω‖ₑ ≤ c := by
      have k := K_bounds hz (V X B a ω).toNat
      rw [Real.eNorm_of_nonneg k.1]; exact ENNReal.ofReal_le_ofReal k.2
    calc
      _ ≤ ∫⁻ ω, ‖P[centered P X a | outsideSumSigma X B a] ω‖ₑ * c ∂P :=
        lintegral_mono fun ω => by
          rw [eNorm_mul]; gcongr; exact gb ω
      _ = _ := lintegral_mul_const _ ((stronglyMeasurable_condExp.mono mle).measurable.eNorm)
  rw [split, add_mul, add_mul]
  exact (eNorm_sub_le ..).trans (add_le_add
    ((eNorm_sub_le ..).trans (add_le_add aBound dBound)) qBound)

end Estimate
end ZeroOccurrence

open ZeroOccurrence MeasureTheory ProbabilityTheory ProbabilityTheory.ChenStein
open scoped ENNReal NNReal
variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
/-- **Probability of no occurrence** (Arratia, Goldstein and Gordon 1989, Theorem 1, second part):
in the dependent Bernoulli setting under a probability measure (nonempty countable `I`, measurable
`X_α ∈ {0, 1}`, every `p_α > 0`, `λ = ∑ p_α < ∞`, `α ∈ B_α`),
`|P(W = 0) - e^{-λ}| ≤ (b₁ + b₂ + b₃')(1 - e^{-λ})/λ`, and if `b₁ + b₂ + b₃ < ∞` this is
`< (1 ∧ λ^{-1})(b₁ + b₂ + b₃)` (strict because `b₁ > 0`).

Source: Arratia, Goldstein and Gordon (1989), Theorem 1, second part (not read; unverified).
Proof derived here. -/
public theorem abs_prob_W_eq_zero_sub_exp_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℕ) (B : I → Set I) (hX : BernoulliSetting P X B) :
    ENNReal.ofReal |P.real {ω | W X ω = 0} - Real.exp (-lam P X)| ≤
        (b₁ P X B + b₂ P X B + b₃' P X B) *
          ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) ∧
      (b₁ P X B + b₂ P X B + b₃ P X B ≠ ⊤ →
        (b₁ P X B + b₂ P X B + b₃' P X B) *
            ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) <
          ENNReal.ofReal (min 1 (lam P X)⁻¹) * (b₁ P X B + b₂ P X B + b₃ P X B)) := by
  let z := lam P X
  let c := ENNReal.ofReal (factor z)
  have hz : 0 < z := intensity_pos P X B hX
  have small := factor_lt hz
  have sum := error_sum P X B hX
  constructor
  · rw [← Real.eNorm_eq_ofReal_abs, ← sum.tsum_eq]
    apply (eNorm_tsum_le_tsum_eNorm).trans
    calc
      _ ≤ ∑' a, (localOne P X B a + localTwo P X B a + localThree P X B a) * c :=
        tsum_le_tsum (error_bound P X B hX)
      _ = _ := by rw [ENNReal.tsum_mul_right, tsum_add, tsum_add]; rfl
  · intro finite
    have positive : 0 < b₁ P X B := by
      obtain ⟨a⟩ := hX.nonempty
      have term := ENNReal.mul_pos (hX.pos a).ne' (hX.pos a).ne'
      exact term.trans_le ((le_tsum (f := fun i : B a => pr P X a * pr P X i) ⟨a, hX.mem a⟩).trans
        (le_tsum (f := localOne P X B) a))
    let total := b₁ P X B + b₂ P X B + b₃ P X B
    have tpos : 0 < total := positive.trans_le (le_self_add.trans le_self_add)
    have cmp : c < ENNReal.ofReal (min 1 z⁻¹) :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_min zero_lt_one (inv_pos.mpr hz))).mpr small.2
    calc
      _ ≤ total * c := by dsimp only [total, c, factor, z]; gcongr; exact b₃'_le_b₃ P X B hX
      _ = c * total := mul_comm ..
      _ < _ := ENNReal.mul_lt_mul_left tpos.ne' finite cmp

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
