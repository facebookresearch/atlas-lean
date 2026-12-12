/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.QuantileRegression
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quantile regression loss tests

* `ρ_τ(0) = 0` for every `τ`.
* For `τ = 1/2`, `ρ_τ(u) = |u| / 2`: `ρ_{1/2}(-1) = 1/2` and `ρ_{1/2}(1) = 1/2`.
* At the endpoints, `ρ_0(u) = 0` for `u ≥ 0` and `ρ_1(u) = 0` for `u ≤ 0`.
* For the Dirac distribution at `0`, the loss at `θ` is `ρ_τ(-θ)`: `1/2` for `τ = 1/2` and
  `θ = 1`, and `0` for `θ = 0`.
* At the levels `τ = 0` and `τ = 1`, for the Dirac distribution at `0`: the loss at `θ = 1` is
  `1` for `τ = 0` and `0` for `τ = 1`, and at `θ = -1` it is `0` for `τ = 0` and `1` for `τ = 1`.
* A law without a first moment, with mass `2^{-(k+1)}` at `2^{k+1}` for `k ∈ ℕ`: `ρ_{1/2}(·)` is
  not integrable, so the loss at `τ = 1/2` and `θ = 0` is `0` by the convention of the Bochner
  integral, whereas the expectation is `+∞`. At `τ = 0` and `θ = 4`, where `ρ_0(z - 4)` is
  `(4 - z)⁺`, the loss is the genuine expectation `1`, with no first moment.
* For the Dirac distribution at `0`, with `τ = 0` and `τ' = 1`, the quantile midpoint
  `F⁻¹(1/2) = 0` minimizes `θ ↦ ∫_0^1 |F⁻¹(ω) - θ| dω`, but `F(0) = 1 ≠ 1/2`: the description
  of the minimizers as the `θ` with `F(θ) = (τ + τ')/2` needs the continuity of `F`.
* For the law with mass `1/2` at `0` and at `1`, with `τ = 0` and `τ' = 1`, `F⁻¹` jumps at `1/2`
  from `0` to `1`, and both `θ = 0 = F⁻¹(1/2)` and `θ = 1` minimize
  `θ ↦ ∫_0^1 |F⁻¹(ω) - θ| dω`, with value `1/2`: the uniqueness of the minimizer needs the
  continuity of `F⁻¹` at `(τ + τ')/2`.
* For the uniform law on `[0, 1]`, with `τ = 0` and `τ' = 1`, `F` is continuous and `F⁻¹` is
  continuous on `(0, 1)`, in particular at `1/2`: the midpoint `1/2` is the unique minimizer, and
  the set of minimizers is `{θ : F(θ) = 1/2} = {1/2}`.
-/

@[expose] public section

namespace Cslib.MachineLearning.QuantileRegressionTests

open MeasureTheory ProbabilityTheory Set
open Cslib.MachineLearning.QuantileRegression

/-- The median level `τ = 1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The Dirac distribution at `0`. -/
noncomputable def dirac0 : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩

theorem checkFunction_zero (τ : unitInterval) : checkFunction τ 0 = 0 := by
  simp [checkFunction]

theorem checkFunction_half_neg_one : checkFunction half (-1) = 1 / 2 := by
  norm_num [checkFunction, half]

theorem checkFunction_half_one : checkFunction half 1 = 1 / 2 := by
  norm_num [checkFunction, half]

theorem checkFunction_zero_level {u : ℝ} (hu : 0 ≤ u) : checkFunction 0 u = 0 := by
  simp [checkFunction, not_lt.2 hu]

theorem checkFunction_one_level {u : ℝ} (hu : u ≤ 0) : checkFunction 1 u = 0 := by
  rcases hu.lt_or_eq with h | h
  · simp [checkFunction, h]
  · simp [checkFunction, h]

theorem quantileRegressionLoss_dirac (τ : unitInterval) (θ : ℝ) :
    quantileRegressionLoss τ dirac0 θ = checkFunction τ (-θ) := by
  simp [quantileRegressionLoss, dirac0, integral_dirac]

theorem quantileRegressionLoss_dirac_half : quantileRegressionLoss half dirac0 1 = 1 / 2 := by
  rw [quantileRegressionLoss_dirac, checkFunction_half_neg_one]

theorem quantileRegressionLoss_dirac_zero (τ : unitInterval) :
    quantileRegressionLoss τ dirac0 0 = 0 := by
  rw [quantileRegressionLoss_dirac, neg_zero, checkFunction_zero]

theorem integrable_checkFunction_dirac (τ : unitInterval) (θ : ℝ) :
    Integrable (fun z => checkFunction τ (z - θ)) (dirac0 : Measure ℝ) :=
  integrable_checkFunction τ (integrable_dirac (by simp)) θ

lemma cdf_dirac_zero (x : ℝ) : cdf (Measure.dirac (0 : ℝ)) x = if 0 ≤ x then 1 else 0 := by
  rw [cdf_eq_real]
  split_ifs with hx <;> simp [Measure.real, hx]

lemma cdfQuantile_dirac_half : cdfQuantile (Measure.dirac (0 : ℝ)) (1 / 2) = 0 := by
  have hu : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : ∀ x : ℝ, cdfQuantile (Measure.dirac (0 : ℝ)) (1 / 2) ≤ x ↔ 0 ≤ x := by
    intro x
    rw [cdfQuantile_le_iff _ hu, cdf_dirac_zero]
    split_ifs with hx <;> norm_num [hx]
  exact le_antisymm ((key 0).2 le_rfl) ((key _).1 le_rfl)

/-- For the Dirac distribution at `0`, `θ = 0` minimizes `θ ↦ ∫_0^1 |F⁻¹(ω) - θ| dω`. -/
theorem isMinOn_dirac :
    IsMinOn (fun θ => ∫ ω in (0 : ℝ)..1, |cdfQuantile (Measure.dirac (0 : ℝ)) ω - θ|) univ 0 := by
  have h := (isMinOn_integral_abs_cdfQuantile_sub (μ := Measure.dirac (0 : ℝ))
    (integrable_dirac (by simp)) (τ := 0) (τ' := 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ zero_lt_one).1
  rwa [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, cdfQuantile_dirac_half] at h

/-- ... while `F(0) = 1` is not `1/2`. -/
theorem cdf_dirac_zero_ne : cdf (Measure.dirac (0 : ℝ)) 0 ≠ ((0 : ℝ) + 1) / 2 := by
  rw [cdf_dirac_zero]
  norm_num

/-! ### The levels `τ = 0` and `τ = 1` -/

theorem quantileRegressionLoss_dirac_zero_level_one : quantileRegressionLoss 0 dirac0 1 = 1 := by
  rw [quantileRegressionLoss_dirac]
  norm_num [checkFunction]

theorem quantileRegressionLoss_dirac_zero_level_neg_one :
    quantileRegressionLoss 0 dirac0 (-1) = 0 := by
  rw [quantileRegressionLoss_dirac]
  norm_num [checkFunction]

theorem quantileRegressionLoss_dirac_one_level_one : quantileRegressionLoss 1 dirac0 1 = 0 := by
  rw [quantileRegressionLoss_dirac]
  norm_num [checkFunction]

theorem quantileRegressionLoss_dirac_one_level_neg_one :
    quantileRegressionLoss 1 dirac0 (-1) = 1 := by
  rw [quantileRegressionLoss_dirac]
  norm_num [checkFunction]

/-! ### A law without a first moment -/

open scoped ENNReal

/-- The law with mass `2^{-(k+1)}` at `2^{k+1}`, for `k ∈ ℕ`. -/
noncomputable def heavyMeasure : Measure ℝ :=
  Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((2 : ℝ) ^ (k + 1))

instance : IsProbabilityMeasure heavyMeasure := by
  constructor
  rw [heavyMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The law `heavyMeasure` as a probability distribution. -/
noncomputable def heavy : ProbabilityMeasure ℝ := ⟨heavyMeasure, inferInstance⟩

/-- `heavyMeasure` has no finite first moment. -/
theorem not_integrable_abs_heavy : ¬ Integrable (fun z : ℝ => |z|) heavyMeasure := by
  intro h
  have hterm : ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) * ‖|(2 : ℝ) ^ (k + 1)|‖ₑ = 1 := by
    intro k
    rw [Real.eNorm_eq_ofReal_abs, abs_abs, abs_of_pos (by positivity), ENNReal.ofReal_pow
      (by norm_num), ENNReal.ofReal_ofNat, ← mul_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have hlin : ∫⁻ z, ‖|z|‖ₑ ∂heavyMeasure = ⊤ := by
    rw [heavyMeasure, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero
  exact absurd h.2 (by rw [HasFiniteIntegral, hlin]; exact lt_irrefl _)

/-- For `τ = 1/2`, `|u| = 2 ρ_τ(u)`. -/
theorem abs_eq_two_mul_checkFunction_half (u : ℝ) : |u| = 2 * checkFunction half u := by
  unfold checkFunction half
  split_ifs with hu
  · rw [abs_of_neg hu]
    push_cast
    ring
  · rw [abs_of_nonneg (not_lt.1 hu)]
    push_cast
    ring

/-- For `heavy` at level `1/2` and centre `0`, the loss integrand is not integrable,
so the Bochner integral is `0`. -/
theorem quantileRegressionLoss_heavy : quantileRegressionLoss half heavy 0 = 0 := by
  refine integral_undef fun h => not_integrable_abs_heavy ?_
  have : (fun z : ℝ => |z|) = fun z => 2 * checkFunction half (z - 0) := by
    funext z
    rw [sub_zero, abs_eq_two_mul_checkFunction_half]
  rw [this]
  exact h.const_mul 2

/-- At `τ = 0` and `θ = 4` the loss of `heavy` is the expectation `1`: only the atom at `2`, of
mass `1/2`, has `ρ_0(z - 4) = (4 - z)⁺ = 2` nonzero. -/
theorem quantileRegressionLoss_heavy_zero_level : quantileRegressionLoss 0 heavy 4 = 1 := by
  have hnn : ∀ z : ℝ, 0 ≤ checkFunction 0 (z - 4) := fun z => checkFunction_nonneg 0 _
  rw [quantileRegressionLoss, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hnn)
    ((measurable_checkFunction 0).comp (measurable_id.sub_const 4)).aestronglyMeasurable]
  have hterm : ∀ k : ℕ, k ≠ 0 → ENNReal.ofReal (checkFunction 0 ((2 : ℝ) ^ (k + 1) - 4)) = 0 := by
    intro k hk
    rw [checkFunction_zero_level, ENNReal.ofReal_zero]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  change (∫⁻ z, ENNReal.ofReal (checkFunction 0 (z - 4)) ∂heavyMeasure).toReal = 1
  rw [heavyMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [tsum_eq_single 0 fun k hk => by rw [hterm k hk, mul_zero]]
  norm_num [checkFunction]

/-! ### A quantile function that jumps at the midpoint -/

/-- The law with mass `1/2` at `0` and at `1`. -/
noncomputable def bern : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure bern := by
  constructor
  simp only [bern, smul_apply, add_apply, measure_univ,
    smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem integrable_bern : Integrable id bern :=
  ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
    (by norm_num)

lemma cdf_bern (x : ℝ) :
    cdf bern x = (if 0 ≤ x then 1 / 2 else 0) + if 1 ≤ x then 1 / 2 else 0 := by
  rw [cdf_eq_real]
  simp only [bern, measureReal_def, smul_apply, add_apply,
    smul_eq_mul]
  by_cases h0 : 0 ≤ x <;> by_cases h1 : 1 ≤ x <;> norm_num [h0, h1, ENNReal.toReal_mul]

lemma cdfQuantile_bern_left {ω : ℝ} (hω : ω ∈ Ioc (0 : ℝ) (1 / 2)) : cdfQuantile bern ω = 0 := by
  have hu : ω ∈ Ioo (0 : ℝ) 1 := ⟨hω.1, by linarith [hω.2]⟩
  refine le_antisymm ((cdfQuantile_le_iff bern hu).2 ?_) ?_
  · rw [cdf_bern]
    norm_num
    exact hω.2
  · by_contra hlt
    have h := (cdfQuantile_le_iff bern hu (x := cdfQuantile bern ω)).1 le_rfl
    have h0 : ¬ 0 ≤ cdfQuantile bern ω := by linarith
    have h1 : ¬ 1 ≤ cdfQuantile bern ω := by linarith
    simp only [cdf_bern, h0, h1, ite_false] at h
    linarith [hω.1]

lemma cdfQuantile_bern_right {ω : ℝ} (hω : ω ∈ Ioo (1 / 2 : ℝ) 1) : cdfQuantile bern ω = 1 := by
  have hu : ω ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hω.1], hω.2⟩
  refine le_antisymm ((cdfQuantile_le_iff bern hu).2 ?_) ?_
  · rw [cdf_bern]
    norm_num
    exact hω.2.le
  · by_contra hlt
    have h := (cdfQuantile_le_iff bern hu (x := cdfQuantile bern ω)).1 le_rfl
    simp only [cdf_bern, hlt, ite_false, add_zero] at h
    split_ifs at h <;> linarith [hω.1]

lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : EqOn f g (Ioo a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- The integral `∫_0^1 |F⁻¹(ω) - θ| dω` for `bern` is `|θ|/2 + |1 - θ|/2`. -/
theorem integral_bern (θ : ℝ) :
    ∫ ω in (0 : ℝ)..1, |cdfQuantile bern ω - θ| = |θ| / 2 + |1 - θ| / 2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_cdfQuantile_sub integrable_bern h0 hm θ)
    (intervalIntegrable_abs_cdfQuantile_sub integrable_bern hm h1 θ)]
  rw [intervalIntegral_congr_Ioo (a := 0) (b := 1 / 2) (f := fun ω => |cdfQuantile bern ω - θ|)
      (g := fun _ => |θ|) (by norm_num) fun ω hω => by
      simp only
      rw [cdfQuantile_bern_left ⟨hω.1, hω.2.le⟩, zero_sub, abs_neg],
    intervalIntegral_congr_Ioo (a := 1 / 2) (b := 1) (f := fun ω => |cdfQuantile bern ω - θ|)
      (g := fun _ => |1 - θ|) (by norm_num) fun ω hω => by
      simp only
      rw [cdfQuantile_bern_right hω]]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma cdfQuantile_bern_half : cdfQuantile bern ((0 + 1) / 2) = 0 :=
  cdfQuantile_bern_left ⟨by norm_num, by norm_num⟩

/-- A negative control: `F⁻¹` is not continuous at `1/2` for `bern`, and the minimizer is not
unique: `θ = 1`, as well as `θ = F⁻¹(1/2) = 0`, minimizes `θ ↦ ∫_0^1 |F⁻¹(ω) - θ| dω`. -/
theorem not_unique_minimizer_bern :
    IsMinOn (fun θ => ∫ ω in (0 : ℝ)..1, |cdfQuantile bern ω - θ|) univ 1 ∧
      (1 : ℝ) ≠ cdfQuantile bern ((0 + 1) / 2) := by
  have hmin := (isMinOn_integral_abs_cdfQuantile_sub (μ := bern) integrable_bern (τ := 0)
    (τ' := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one).1
  rw [cdfQuantile_bern_half] at hmin
  refine ⟨isMinOn_univ_iff.2 fun θ => ?_, by rw [cdfQuantile_bern_half]; norm_num⟩
  have h := isMinOn_univ_iff.1 hmin θ
  simp only [integral_bern] at h ⊢
  norm_num at h ⊢
  exact h

/-! ### The uniform law on `[0, 1]` -/

/-- The uniform law on `[0, 1]`. -/
noncomputable def unifI : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unifI :=
  ⟨by rw [unifI, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; simp⟩

theorem integrable_unifI : Integrable id unifI :=
  continuous_id.integrableOn_Icc

lemma cdf_unifI (x : ℝ) : cdf unifI x = max (min x 1) 0 := by
  have hset : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [cdf_eq_real, measureReal_def, unifI, Measure.restrict_apply measurableSet_Iic, hset,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal']

lemma continuous_cdf_unifI : Continuous (cdf unifI) := by
  have : (cdf unifI : ℝ → ℝ) = fun x => max (min x 1) 0 := funext cdf_unifI
  rw [this]
  fun_prop

lemma cdfQuantile_unifI {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) : cdfQuantile unifI ω = ω := by
  refine le_antisymm ((cdfQuantile_le_iff unifI hω).2 ?_) ?_
  · rw [cdf_unifI, min_eq_left hω.2.le, max_eq_left hω.1.le]
  · by_contra hlt
    have h := (cdfQuantile_le_iff unifI hω (x := cdfQuantile unifI ω)).1 le_rfl
    rw [cdf_unifI] at h
    have h1 : min (cdfQuantile unifI ω) 1 < ω := (min_le_left _ _).trans_lt (not_le.1 hlt)
    have h2 : max (min (cdfQuantile unifI ω) 1) 0 < ω := max_lt h1 hω.1
    linarith

/-- For the uniform law, `F⁻¹` is continuous at `1/2`, and `1/2` is the unique minimizer. -/
theorem unique_minimizer_unifI (θ : ℝ)
    (hθ : IsMinOn (fun θ => ∫ ω in (0 : ℝ)..1, |cdfQuantile unifI ω - θ|) univ θ) :
    θ = 1 / 2 := by
  have hcont : ContinuousAt (cdfQuantile unifI) ((0 + 1) / 2) := by
    have hev : cdfQuantile unifI =ᶠ[nhds ((0 + 1) / 2 : ℝ)] id :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
        fun ω hω => cdfQuantile_unifI hω
    exact continuousAt_id.congr hev.symm
  have h := (isMinOn_integral_abs_cdfQuantile_sub (μ := unifI) integrable_unifI (τ := 0)
    (τ' := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one).2.1 hcont θ hθ
  rw [h, cdfQuantile_unifI ⟨by norm_num, by norm_num⟩]
  norm_num

/-- For the uniform law, `F` is continuous and the set of minimizers is
`{θ : F(θ) = 1/2} = {1/2}`. -/
theorem minimizers_unifI :
    {θ | IsMinOn (fun θ => ∫ ω in (0 : ℝ)..1, |cdfQuantile unifI ω - θ|) univ θ} = {1 / 2} := by
  rw [(isMinOn_integral_abs_cdfQuantile_sub (μ := unifI) integrable_unifI (τ := 0)
    (τ' := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one).2.2 continuous_cdf_unifI]
  ext θ
  simp only [mem_ofPred_eq, mem_singleton_iff, cdf_unifI]
  constructor
  · intro h
    rcases le_total θ 1 with h1 | h1
    · rw [min_eq_left h1] at h
      rcases le_total θ 0 with h0 | h0
      · rw [max_eq_right h0] at h
        norm_num at h
      · rw [max_eq_left h0] at h
        linarith
    · rw [min_eq_right h1, max_eq_left zero_le_one] at h
      norm_num at h
  · rintro rfl
    norm_num

end Cslib.MachineLearning.QuantileRegressionTests
