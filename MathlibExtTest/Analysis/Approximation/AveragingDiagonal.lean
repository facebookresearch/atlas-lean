/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.AveragingDiagonal
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory MathlibExt.AveragingDiagonal
open scoped Topology unitInterval

namespace AveragingDiagonalTest

private noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma rad_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

variable {a b : ℝ} (hab : a ≤ b)

private noncomputable def sample (n : ℕ) (x : Icc a b) (t : I) : Icc a b :=
  projIcc a b hab ((x : ℝ) - radius n + (2 * radius n) * (t : ℝ))

private lemma sample_cont (n : ℕ) (x : Icc a b) : Continuous (sample hab n x) :=
  continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))

private noncomputable def window (n : ℕ) (x : Icc a b) : Measure (Icc a b) :=
  volume.map (sample hab n x)

private instance (n : ℕ) (x : Icc a b) : IsProbabilityMeasure (window hab n x) :=
  (Measure.isProbabilityMeasure_map_iff (sample_cont hab n x).aemeasurable).mpr inferInstance

private lemma travel (n : ℕ) (x : Icc a b) (t : I) : dist (sample hab n x t) x ≤ radius n := by
  have bd := (LipschitzWith.projIcc hab).dist_le_mul
    ((x : ℝ) - radius n + (2 * radius n) * (t : ℝ)) (x : ℝ)
  rw [projIcc_val, NNReal.coe_one, one_mul, Real.dist_eq] at bd
  apply bd.trans; apply abs_le.mpr; constructor <;>
    nlinarith [t.property.1, t.property.2, mul_nonneg (rad_pos n).le t.property.1,
      mul_nonneg (rad_pos n).le (sub_nonneg.mpr t.property.2)]

private lemma fixed_recovery (f : C(Icc a b, ℝ)) :
    TendstoUniformly (fun n x ↦ ∫ y, f y ∂window hab n x) f atTop := by
  apply (recovery_iff_mean_displacement _).mpr _ f
  intro ε hε
  have hsmall : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hsmall.eventually_lt_const hε] with n hn x
  rw [window, integral_map (f := fun y ↦ dist y x) (sample_cont hab n x).aemeasurable
    ((continuous_id.dist (continuous_const (y := x))).aestronglyMeasurable)]
  have hc := (sample_cont hab n x).dist (continuous_const (y := x))
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have bd := integral_mono hi (integrable_const (radius n)) (travel hab n x)
  rw [integral_const, probReal_univ, one_smul] at bd
  exact bd.trans_lt hn

private lemma window_formula (f : C(Icc a b, ℝ)) (n : ℕ) (x : Icc a b) :
    (∫ y, f y ∂window hab n x) = (((n : ℝ) + 1) / 2) *
      ∫ y in (x : ℝ) - radius n..(x : ℝ) + radius n, f (projIcc a b hab y) := by
  rw [window, integral_map (sample_cont hab n x).aemeasurable f.continuous.aestronglyMeasurable]
  let F := fun u ↦ f (projIcc a b hab u)
  let d := (x : ℝ) - radius n
  let c := 2 * radius n
  change (∫ t : I, F (d + c * (t : ℝ))) = _
  rw [integral_subtype measurableSet_Icc (fun t : ℝ ↦ F (d + c * t)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_mul F
      (show c ≠ 0 from mul_ne_zero (by norm_num) (rad_pos n).ne') d]
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
  rw [show d + c = (x : ℝ) + radius n by dsimp [d, c]; ring]
  congr 1; dsimp [c, radius]; field_simp

-- Jiří Lebl, Basic Analysis I, v6.3, §6.1, Exercise 6.1.11, p. 233. Composition with
-- the clamp is the continuous constant extension. Positive integer radii are indexed by n+1.
example (f : C(Icc a b, ℝ)) : Continuous (fun y ↦ f (projIcc a b hab y)) ∧
    TendstoUniformly (fun (n : ℕ) (x : Icc a b) ↦ (((n : ℝ) + 1) / 2) *
      ∫ y in (x : ℝ) - radius n..(x : ℝ) + radius n, f (projIcc a b hab y)) f atTop := by
  refine ⟨f.continuous.comp continuous_projIcc, ?_⟩
  simpa only [← window_formula] using fixed_recovery hab f

private noncomputable def mid : I := ⟨1 / 2, by constructor <;> norm_num⟩

private lemma mid_mass (n : ℕ) : (window zero_le_one n mid).real {mid}ᶜ = 1 := by
  rw [measureReal_compl (measurableSet_singleton _), probReal_univ]
  suffices (window zero_le_one n mid) {mid} = 0 by simp [Measure.real_def, this]
  rw [window, Measure.map_apply (sample_cont _ _ _).measurable (measurableSet_singleton _)]
  apply measure_mono_null (t := {mid}) _ (measure_singleton _)
  intro t ht; change sample _ n mid t = mid at ht; change t = mid
  have eq := congrArg Subtype.val ht
  change max 0 (min 1 ((1/2 : ℝ) - radius n + (2 * radius n) * (t : ℝ))) = 1/2 at eq
  apply Subtype.ext; change (t : ℝ) = 1/2
  rcases le_total (min 1 ((1/2 : ℝ) - radius n + (2 * radius n) * (t : ℝ))) 0 with h | h
  · rw [max_eq_left h] at eq; norm_num at eq
  · rw [max_eq_right h] at eq
    rcases min_choice (1 : ℝ) ((1/2 : ℝ) - radius n + (2 * radius n) * (t : ℝ)) with h1 | h1
    · rw [h1] at eq; norm_num at eq
    · rw [h1] at eq
      apply mul_left_cancel₀ (rad_pos n).ne'
      linarith

-- The best possible bound at the midpoint is two, at every radius, however small.
example (n : ℕ) (c : ℝ) :
    (∀ f : C(I, ℝ), ‖f‖ ≤ 1 → |(∫ y, f y ∂window zero_le_one n mid) - f mid| ≤ c) ↔ 2 ≤ c := by
  rw [unit_ball_bound_iff, mid_mass, mul_one]

-- The endpoint behaves differently: clamping creates an atom of mass one half at zero,
-- so the least unit-ball error bound there is one, not two.
example (n : ℕ) (c : ℝ) :
    (∀ f : C(I, ℝ), ‖f‖ ≤ 1 → |(∫ y, f y ∂window zero_le_one n 0) - f 0| ≤ c) ↔ 1 ≤ c := by
  rw [unit_ball_bound_iff, measureReal_compl (measurableSet_singleton _), probReal_univ]
  have pre : sample (zero_le_one : (0 : ℝ) ≤ 1) n 0 ⁻¹' {(0 : I)} = Iic mid := by
    ext t; change sample zero_le_one n 0 t = 0 ↔ (t : ℝ) ≤ 1 / 2
    change projIcc 0 1 _ (0 - radius n + 2 * radius n * (t : ℝ)) =
      ⟨0, by constructor <;> norm_num⟩ ↔ _
    rw [projIcc_eq_left zero_lt_one]
    constructor
    · intro h; apply (mul_le_mul_iff_right₀ (rad_pos n)).mp; linarith
    · intro h; have := mul_le_mul_of_nonneg_left h (rad_pos n).le; linarith
  have mass : (window zero_le_one n 0).real {(0 : I)} = 1 / 2 := by
    rw [Measure.real_def, window, Measure.map_apply (sample_cont _ _ _).measurable
      (measurableSet_singleton _), pre, unitInterval.volume_Iic, ENNReal.toReal_ofReal mid.2.1]
    rfl
  rw [mass]; norm_num

-- Thus convergence for every fixed function does not extend to the whole unit ball.
example : ¬ (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : I, ∀ f : C(I, ℝ), ‖f‖ ≤ 1 →
    |(∫ y, f y ∂window zero_le_one n x) - f x| ≤ ε) := by
  intro H; have h := (unit_ball_recovery_iff _).mp H (1/2) (by norm_num)
  obtain ⟨n, hn⟩ := h.exists; have := hn mid; rw [mid_mass] at this; norm_num at this

-- The diagonal Dirac family is exact even uniformly over all tests.
example : ∀ ε > (0 : ℝ), ∀ᶠ _n : ℕ in atTop, ∀ x : I, ∀ f : C(I, ℝ), ‖f‖ ≤ 1 →
    |(∫ y, f y ∂Measure.dirac x) - f x| ≤ ε := by
  apply (unit_ball_recovery_iff (fun _ (x : I) ↦ Measure.dirac x)).mpr; intro ε hε
  exact Eventually.of_forall fun _ x ↦ by simp [Measure.real_def, hε.le]

-- Constant transport to the left endpoint cannot recover all continuous tests: the mean
-- displacement at the right endpoint stays one.
example : ¬ (∀ f : C(I, ℝ), TendstoUniformly
    (fun (_ : ℕ) (_ : I) ↦ ∫ y, f y ∂Measure.dirac (0 : I)) f atTop) := by
  intro H
  have h := (recovery_iff_mean_displacement (fun _ (_ : I) ↦ Measure.dirac (0 : I))).mp H
  obtain ⟨n, hn⟩ := (h 1 zero_lt_one).exists; have bad := hn (1 : I)
  simp [Subtype.dist_eq, Real.dist_eq] at bad

end AveragingDiagonalTest
