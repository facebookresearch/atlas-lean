/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.DensityProjection

import Mathlib.Tactic

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.DensityProjection

open MeasureTheory Filter Topology MathlibExt.Probability.Statistics.DensityProjection

/-- Concrete test: for `p = 1`, `q = 2` the squared `L²` discrepancy function is `1 / 2`, its
derivative in `q` is `3 / 4` (`(-2 (p - q) q - (p - q)²) / q² = (4 - 1) / 4`), and the bracket
`f + q f₂'` is `2 (q - p) = 2`. -/
example : squaredL2Discrepancy 1 2 = 1 / 2 ∧ squaredL2Deriv 1 2 = 3 / 4 ∧
    squaredL2Discrepancy 1 2 + 2 * squaredL2Deriv 1 2 = 2 * (2 - 1) := by
  unfold squaredL2Discrepancy squaredL2Deriv
  norm_num

/-- Concrete test: the squared `L²` discrepancy function at `p = 3`, `q = 1` is
`(3 - 1)² / 1 = 4`, and its derivative in `q` there is
`(-2 (3 - 1) * 1 - (3 - 1)²) / 1 = -8`, which `hasDerivAt_squaredL2Discrepancy` confirms. -/
example : squaredL2Discrepancy 3 1 = 4 ∧ squaredL2Deriv 3 1 = -8 ∧
    HasDerivAt (squaredL2Discrepancy 3) (-8) 1 := by
  refine ⟨by norm_num [squaredL2Discrepancy], by norm_num [squaredL2Deriv], ?_⟩
  have := hasDerivAt_squaredL2Discrepancy (p := 3) (q := 1) one_ne_zero
  convert this using 1
  norm_num [squaredL2Deriv]

/-- Concrete test: Kullback–Leibler at `p = q = 2`: `f = 0`, `∂f/∂q = -1 / 2`, bracket
`f + q f₂' = -1 = -p / q`. -/
example : klDiscrepancy 2 2 = 0 ∧ klDeriv 2 2 = -1 / 2 ∧
    klDiscrepancy 2 2 + 2 * klDeriv 2 2 = -(2 / 2) := by
  unfold klDiscrepancy klDeriv
  norm_num

/-- Concrete test: for the Kullback–Leibler discrepancy function at `p = 0` (where the paper's
`(p/q) log (p/q)` is `0`) the derivative formula and the bracket are `0`, consistent with
`-p / q = 0`. -/
example (q : ℝ) (hq : q ≠ 0) :
    klDeriv 0 q = 0 ∧ klDiscrepancy 0 q + q * klDeriv 0 q = -(0 / q) := by
  refine ⟨by simp [klDeriv], kl_bracket hq⟩

/-- The Kullback–Leibler distance of a density from itself is `0`, whatever the density
(including points where it vanishes), for every reference measure. -/
example (μ : Measure ℝ) (p : ℝ → ℝ) : discrepancyDistance μ klDiscrepancy p p = 0 := by
  unfold discrepancyDistance
  have : ∀ y, klDiscrepancy (p y) (p y) * p y = 0 := by
    intro y
    by_cases h : p y = 0
    · simp [h]
    · simp [klDiscrepancy, div_self h]
  simp [this]

/-- The squared `L²` distance of a density from itself is `0`. -/
example (μ : Measure ℝ) (p : ℝ → ℝ) : discrepancyDistance μ squaredL2Discrepancy p p = 0 := by
  unfold discrepancyDistance
  have : ∀ y, squaredL2Discrepancy (p y) (p y) * p y = 0 := by
    intro y; simp [squaredL2Discrepancy]
  simp [this]

/-- A member that vanishes identically is not admissible: its distance by the formula is `0`, which
is why `projectionSet` ranges over an explicit set `Θ` and `admissibleParameters` excludes it. -/
example (μ : Measure ℝ) [NeZero μ] (p : ℝ → ℝ) :
    discrepancyDistance μ squaredL2Discrepancy p (fun _ => 0) = 0 ∧
      (0 : Fin 1 → ℝ) ∉
        admissibleParameters μ squaredL2Discrepancy p (fun (_ : Fin 1 → ℝ) _ => 0) := by
  refine ⟨by simp [discrepancyDistance, squaredL2Discrepancy], fun h => ?_⟩
  have := h.2
  simp only [ne_eq, not_true_eq_false, Filter.eventually_false_iff_eq_bot] at this
  exact NeZero.ne _ (Measure.measure_univ_eq_zero.1 (by simpa [ae_eq_bot] using this))

/-- With no parameters (`k = 0`) every `β` is a minimizer over `Θ = univ`, and the projection
parameter is the unique element. -/
example (μ : Measure ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (g : (Fin 0 → ℝ) → ℝ → ℝ) :
    projectionParameter μ Set.univ f p g ∈ projectionSet μ Set.univ f p g := by
  refine projectionParameter_mem ⟨fun _ => 0, ⟨Set.mem_univ _, ?_⟩, ?_⟩
  · intro β _
    rw [Subsingleton.elim β (fun _ => 0)]
  · intro β hβ
    exact Subsingleton.elim _ _

/-- The truncated series with one basis function `b(y) = y` has parameter-gradient `y`. -/
example (q : ℝ → ℝ) (β : Fin 1 → ℝ) (y : ℝ) :
    modelGradient (truncatedSeries q (fun _ y => y)) β 0 y = y :=
  modelGradient_truncatedSeries q (fun _ y => y) β 0 y

/-- The truncated series evaluates as `q(y) + ∑ βⱼ bⱼ(y)`: with `q = 1`, `b₀(y) = y`,
`b₁(y) = y²`, `β = (2, 3)` and `y = 2`: `1 + 4 + 12 = 17`. -/
example : truncatedSeries (fun _ => (1 : ℝ)) (![fun y => y, fun y => y ^ 2]) ![2, 3] 2 = 17 := by
  simp [truncatedSeries, Fin.sum_univ_two]
  norm_num


/-! ### Gibbs' inequality for `discrepancyDistance` -/

/-- For `p ≥ 0` and `g > 0`, both `μ`-integrable with integral one, the Kullback–Leibler
distance `∫ f(p, g) g dμ` is `≥ 0` (when the integrand is not integrable it is the junk `0`). -/
theorem gibbs (μ : Measure ℝ) {p g : ℝ → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hg0 : ∀ y, 0 < g y)
    (hp : Integrable p μ) (hg : Integrable g μ) (hp1 : ∫ y, p y ∂μ = 1)
    (hg1 : ∫ y, g y ∂μ = 1) : 0 ≤ discrepancyDistance μ klDiscrepancy p g := by
  unfold discrepancyDistance
  have hpt : ∀ y, p y - g y ≤ klDiscrepancy (p y) (g y) * g y := by
    intro y
    have hgy := hg0 y
    rcases (hp0 y).eq_or_lt with h | h
    · rw [← h]; simp [klDiscrepancy]; linarith
    · have hx : 0 < p y / g y := div_pos h hgy
      have hlog := Real.one_sub_inv_le_log_of_pos hx
      have e1 : klDiscrepancy (p y) (g y) * g y = p y * Real.log (p y / g y) := by
        unfold klDiscrepancy; field_simp
      have e2 : p y * (1 - (p y / g y)⁻¹) = p y - g y := by field_simp
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_left hlog h.le
  by_cases hint : Integrable (fun y => klDiscrepancy (p y) (g y) * g y) μ
  · have := integral_mono (f := fun y => p y - g y) (hp.sub hg) hint hpt
    rw [integral_sub hp hg, hp1, hg1, sub_self] at this
    exact this
  · rw [integral_undef hint]

/-! ### A non-normalized member can be admissible: `β = 0` of an exponential family over `ℝ`

With Lebesgue measure on `ℝ`, the member `g(·; 0) = 1` of an exponential family is admissible but
not a density, and its Kullback–Leibler value is below every genuine one. So `Θ` must consist of
parameters whose member is a density (`densityParameters`). -/

/-- `p = ½ · 1_[0, 2]`, a probability density on `ℝ` (differential entropy `log 2 > 0`). -/
noncomputable def pU : ℝ → ℝ := (Set.Icc (0 : ℝ) 2).indicator fun _ => (1 / 2 : ℝ)

lemma pU_nonneg (y : ℝ) : 0 ≤ pU y := by
  unfold pU; by_cases h : y ∈ Set.Icc (0 : ℝ) 2 <;> simp [h]

lemma integrable_pU : Integrable pU := by
  unfold pU
  exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc

lemma integral_pU : ∫ y, pU y = 1 := by
  unfold pU
  rw [integral_indicator measurableSet_Icc, setIntegral_const]
  simp [Measure.real, Real.volume_Icc]

lemma expFamily_volume_zero {k : ℕ} (b : Fin k → ℝ → ℝ) : expFamily volume b 0 = fun _ => 1 := by
  funext y
  simp [expFamily, expFamilyLogPartition, integral_const, Measure.real]

lemma klIntegrand_pU (y : ℝ) :
    klDiscrepancy (pU y) 1 * 1 =
      (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ) * Real.log (1 / 2)) y := by
  unfold pU; by_cases h : y ∈ Set.Icc (0 : ℝ) 2 <;> simp [klDiscrepancy, h]

/-- The constant member `g(·; 0) = 1` (not a density on `ℝ`) is admissible. -/
theorem zero_mem_admissibleParameters {k : ℕ} (b : Fin k → ℝ → ℝ) :
    (0 : Fin k → ℝ) ∈ admissibleParameters volume klDiscrepancy pU (expFamily volume b) := by
  refine ⟨?_, ?_⟩
  · rw [expFamily_volume_zero]
    simp_rw [klIntegrand_pU]
    exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  · simp [expFamily_volume_zero]

/-- Its distance is `log (1/2) < 0`. -/
theorem discrepancyDistance_zero {k : ℕ} (b : Fin k → ℝ → ℝ) :
    discrepancyDistance volume klDiscrepancy pU (expFamily volume b 0) = Real.log (1 / 2) := by
  unfold discrepancyDistance
  rw [expFamily_volume_zero]
  simp_rw [klIntegrand_pU]
  rw [integral_indicator measurableSet_Icc, setIntegral_const]
  simp [Measure.real, Real.volume_Icc]

/-- Hence, with `Θ = admissibleParameters` and Lebesgue measure on `ℝ`,
no parameter whose member is normalized is in `projectionSet`, for every basis `b`; so the
hypotheses `hZ` (at `β₀`) and `hβ₀` of `expFamily_moment_matching` cannot both hold for this `p`
and this `Θ`. -/
theorem not_mem_projectionSet {k : ℕ} (b : Fin k → ℝ → ℝ) {β₀ : Fin k → ℝ}
    (hZ : Integrable (fun y => Real.exp (∑ j, β₀ j * b j y)) volume) :
    β₀ ∉ projectionSet volume (admissibleParameters volume klDiscrepancy pU (expFamily volume b))
      klDiscrepancy pU (expFamily volume b) := by
  intro h
  have h1 := h.2 0 (zero_mem_admissibleParameters b)
  rw [discrepancyDistance_zero] at h1
  have hpos := integral_exp_pos (μ := volume) hZ
  have hform : ∀ y, expFamily volume b β₀ y =
      (∫ y, Real.exp (∑ j, β₀ j * b j y))⁻¹ * Real.exp (∑ j, β₀ j * b j y) := by
    intro y
    unfold expFamily expFamilyLogPartition
    rw [Real.exp_sub, Real.exp_log hpos, div_eq_inv_mul, mul_comm]
  have hgi : Integrable (expFamily volume b β₀) volume := by
    have : expFamily volume b β₀ = fun y =>
        (∫ y, Real.exp (∑ j, β₀ j * b j y))⁻¹ * Real.exp (∑ j, β₀ j * b j y) := funext hform
    rw [this]; exact hZ.const_mul _
  have h2 := gibbs volume pU_nonneg (fun y => expFamily_pos volume b β₀ y) integrable_pU hgi
    integral_pU (integral_expFamily volume b β₀ hZ)
  have h3 : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-! ### A non-degenerate instance of every hypothesis of `expFamily_moment_matching`

Reference measure `μ₂ = δ₀ + δ₁`, one parameter, basis `b(y) = y` (the Bernoulli/logistic family
`g(1; β) = e^β / (1 + e^β)`, `g(0; β) = 1 / (1 + e^β)`), target `p = 1/2`, `Θ = s = univ`,
`β₀ = 0`. -/

noncomputable abbrev μ₂ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1

instance : NeZero μ₂ := ⟨by
  intro h
  have := congrArg (fun m : Measure ℝ => m Set.univ) h
  simp at this⟩

lemma integrable_μ₂ (f : ℝ → ℝ) : Integrable f μ₂ :=
  (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

lemma integral_μ₂ (f : ℝ → ℝ) : ∫ y, f y ∂μ₂ = f 0 + f 1 := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [integral_dirac]

lemma ae_μ₂ {P : ℝ → Prop} (h0 : P 0) (h1 : P 1) : ∀ᵐ y ∂μ₂, P y := by
  rw [ae_add_measure_iff]
  constructor
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 h0
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 h1

lemma aesm_μ₂ {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) : AEStronglyMeasurable f μ₂ :=
  aestronglyMeasurable_dirac.add_measure aestronglyMeasurable_dirac

/-- The basis function `b(y) = y`. -/
def bId : Fin 1 → ℝ → ℝ := fun _ y => y

/-- The target `p = 1/2` (a density with respect to `μ₂`). -/
noncomputable def pHalf : ℝ → ℝ := fun _ => 1 / 2

lemma logPartition_μ₂ (β : Fin 1 → ℝ) :
    expFamilyLogPartition μ₂ bId β = Real.log (1 + Real.exp (β 0)) := by
  simp [expFamilyLogPartition, integral_μ₂, bId]

lemma hasFDerivAt_C (β : Fin 1 → ℝ) :
    HasFDerivAt (expFamilyLogPartition μ₂ bId)
      ((1 + Real.exp (β 0))⁻¹ • (Real.exp (β 0) •
        (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ))) β := by
  rw [show expFamilyLogPartition μ₂ bId = fun β : Fin 1 → ℝ => Real.log (1 + Real.exp (β 0)) from
    funext logPartition_μ₂]
  have h1 : HasFDerivAt (fun β : Fin 1 → ℝ => β 0)
      (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ) β := hasFDerivAt_apply (0 : Fin 1) β
  exact (h1.exp.const_add 1).log (by positivity)

lemma norm_proj_le : ‖(ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using norm_le_pi_norm x 0

lemma norm_fderiv_C_le (β : Fin 1 → ℝ) : ‖fderiv ℝ (expFamilyLogPartition μ₂ bId) β‖ ≤ 1 := by
  rw [(hasFDerivAt_C β).fderiv, smul_smul, norm_smul]
  have hpos : 0 < 1 + Real.exp (β 0) := by positivity
  have hc : ‖(1 + Real.exp (β 0))⁻¹ * Real.exp (β 0)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hpos]; linarith
  calc ‖(1 + Real.exp (β 0))⁻¹ * Real.exp (β 0)‖ * ‖(ContinuousLinearMap.proj 0 :
        (Fin 1 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 * 1 :=
        mul_le_mul hc norm_proj_le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma expFamily_μ₂ (β : Fin 1 → ℝ) (y : ℝ) :
    expFamily μ₂ bId β y = Real.exp (β 0 * y) / (1 + Real.exp (β 0)) := by
  unfold expFamily
  rw [logPartition_μ₂, Real.exp_sub, Real.exp_log (by positivity)]
  simp [bId]

lemma expFamily_le_one (β : Fin 1 → ℝ) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    expFamily μ₂ bId β y ≤ 1 := by
  rw [expFamily_μ₂, div_le_one (by positivity)]
  rcases hy with rfl | rfl
  · simp; positivity
  · simp

/-- The linear map `L = b(y) • proj - ∇C(β)` in `∂g/∂β = g • L` has norm `≤ 2` at `y ∈ {0, 1}`. -/
lemma norm_L_le (β : Fin 1 → ℝ) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    ‖(∑ j, bId j y • (ContinuousLinearMap.proj j : (Fin 1 → ℝ) →L[ℝ] ℝ)) -
      fderiv ℝ (expFamilyLogPartition μ₂ bId) β‖ ≤ 2 := by
  have h1 : ‖∑ j, bId j y • (ContinuousLinearMap.proj j : (Fin 1 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
    simp only [Fin.sum_univ_one, bId, norm_smul]
    have : ‖y‖ ≤ 1 := by rcases hy with rfl | rfl <;> simp
    calc ‖y‖ * ‖(ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 * 1 :=
          mul_le_mul this norm_proj_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ _ + _ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1 (norm_fderiv_C_le β)
    _ = 2 := by norm_num

lemma fderiv_g (β : Fin 1 → ℝ) (y : ℝ) :
    fderiv ℝ (fun β' => expFamily μ₂ bId β' y) β =
      expFamily μ₂ bId β y • ((∑ j, bId j y • (ContinuousLinearMap.proj j :
        (Fin 1 → ℝ) →L[ℝ] ℝ)) - fderiv ℝ (expFamilyLogPartition μ₂ bId) β) :=
  (hasFDerivAt_expFamily μ₂ bId y β (hasFDerivAt_C β).differentiableAt).fderiv

lemma norm_fderiv_g_le (β : Fin 1 → ℝ) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    ‖fderiv ℝ (fun β' => expFamily μ₂ bId β' y) β‖ ≤ 2 := by
  rw [fderiv_g, norm_smul, Real.norm_of_nonneg (expFamily_pos μ₂ bId β y).le]
  calc expFamily μ₂ bId β y * _ ≤ 1 * 2 :=
        mul_le_mul (expFamily_le_one β hy) (norm_L_le β hy) (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2

lemma hnormR : NormalizationRegularity μ₂ (expFamily μ₂ bId) Set.univ 0 where
  differentiable := Filter.Eventually.of_forall fun y β _ =>
    (hasFDerivAt_expFamily μ₂ bId y β (hasFDerivAt_C β).differentiableAt).differentiableAt
  dominated := ⟨fun _ => 2, integrable_μ₂ _,
    ae_μ₂ (fun β _ => norm_fderiv_g_le β (Or.inl rfl)) (fun β _ => norm_fderiv_g_le β (Or.inr rfl))⟩
  aestronglyMeasurable_nhds := Filter.Eventually.of_forall fun _ => aesm_μ₂ _
  integrable := integrable_μ₂ _
  aestronglyMeasurable_deriv := aesm_μ₂ _

/-- At `y ∈ {0, 1}` the derivative of the KL integrand is `-(1/2) • L`, of norm `≤ 1`. -/
lemma norm_momentBracket_smul_le (β : Fin 1 → ℝ) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    ‖momentBracket klDiscrepancy klDeriv pHalf (expFamily μ₂ bId) β y •
      fderiv ℝ (fun β' => expFamily μ₂ bId β' y) β‖ ≤ 2 := by
  have hg := (expFamily_pos μ₂ bId β y).ne'
  rw [momentBracket_kl pHalf (expFamily μ₂ bId) β y hg, fderiv_g, smul_smul]
  have : -(pHalf y / expFamily μ₂ bId β y) * expFamily μ₂ bId β y = -(1 / 2) := by
    unfold pHalf; field_simp
  rw [this, norm_smul]
  calc ‖-(1 / 2 : ℝ)‖ * _ ≤ 1 * 2 := mul_le_mul (by norm_num) (norm_L_le β hy) (norm_nonneg _)
        zero_le_one
    _ = 2 := one_mul 2

lemma hregR : MomentRegularity μ₂ klDiscrepancy klDeriv pHalf (expFamily μ₂ bId) Set.univ 0 where
  dominated := ⟨fun _ => 2, integrable_μ₂ _,
    ae_μ₂ (fun β _ => norm_momentBracket_smul_le β (Or.inl rfl))
      (fun β _ => norm_momentBracket_smul_le β (Or.inr rfl))⟩
  integrable_nhds := Filter.Eventually.of_forall fun _ => integrable_μ₂ _
  aestronglyMeasurable_deriv := aesm_μ₂ _

lemma integral_pHalf : ∫ y, pHalf y ∂μ₂ = 1 := by
  rw [integral_μ₂]; unfold pHalf; norm_num

/-- `β₀ = 0` minimizes the KL distance over `Θ = univ`: at `β = 0` the member is `1/2 = p`, and
Gibbs' inequality bounds every other distance below by `0`. -/
lemma zero_mem_projectionSet :
    (0 : Fin 1 → ℝ) ∈ projectionSet μ₂ Set.univ klDiscrepancy pHalf (expFamily μ₂ bId) := by
  refine ⟨Set.mem_univ _, fun β _ => ?_⟩
  have h0 : discrepancyDistance μ₂ klDiscrepancy pHalf (expFamily μ₂ bId 0) = 0 := by
    unfold discrepancyDistance
    rw [integral_μ₂]
    simp [expFamily_μ₂, pHalf, klDiscrepancy]
    norm_num
  rw [h0]
  exact gibbs μ₂ (fun _ => by unfold pHalf; norm_num) (fun y => expFamily_pos μ₂ bId β y)
    (integrable_μ₂ _) (integrable_μ₂ _) integral_pHalf
    (integral_expFamily μ₂ bId β (integrable_μ₂ _))

/-- Every hypothesis of `expFamily_moment_matching` holds for this non-degenerate family; the
conclusion here says `∫ b g(·; 0) dμ₂ = ∫ b p dμ₂` (both equal `1/2`). -/
theorem nondegenerate_instance (j : Fin 1) :
    ∫ y, bId j y * expFamily μ₂ bId 0 y ∂μ₂ = ∫ y, bId j y * pHalf y ∂μ₂ :=
  expFamily_moment_matching μ₂ Set.univ bId pHalf (s := Set.univ) (β₀ := 0)
    Filter.univ_mem Filter.univ_mem (fun β _ => (hasFDerivAt_C β).differentiableAt)
    (fun _ _ => integrable_μ₂ _) hnormR hregR zero_mem_projectionSet (integrable_μ₂ _)
    integral_pHalf (fun _ => integrable_μ₂ _) j

/-- The family is not degenerate: its members differ (`g(1; 0) = 1/2`, `g(1; 1) = e/(1+e)`),
and both sides of the moment-matching equation are `1/2`, not `0`. -/
theorem nondegenerate :
    expFamily μ₂ bId 0 1 ≠ expFamily μ₂ bId (fun _ => 1) 1 ∧
      ∫ y, bId 0 y * pHalf y ∂μ₂ = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [expFamily_μ₂, expFamily_μ₂]
    simp only [Pi.zero_apply, Real.exp_zero, mul_one]
    intro h
    have he : Real.exp 1 ≠ 1 := by
      have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
    field_simp at h
    apply he; linarith
  · rw [integral_μ₂]; simp [bId, pHalf]


/-- The members of the exponential family over `μ₂` are probability densities. -/
example (β : Fin 1 → ℝ) : β ∈ densityParameters μ₂ (expFamily μ₂ bId) :=
  expFamily_mem_densityParameters μ₂ bId β (integrable_μ₂ _)

end MathlibExtTest.Probability.Statistics.DensityProjection
