/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.InhomogeneousPoissonProcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for deterministic time change

## Main results

* `MathlibExtTest.Probability.InhomogeneousPoissonProcess.doubleRate`: constant intensity two
  gives a homogeneous Poisson process of rate two, including all four process properties.
* `MathlibExtTest.Probability.InhomogeneousPoissonProcess.linearIntensity_increments`: intensity
  `u ↦ 2 * u` gives Poisson increments with parameter `t ^ 2 - s ^ 2`.
* `MathlibExtTest.Probability.InhomogeneousPoissonProcess.plateau_increments`: intensity
  `u ↦ max 0 (u - 1)` gives zero increments before time one and a positive Poisson parameter
  between times one and two.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.Probability.InhomogeneousPoissonProcess

/-- `MathlibExtTest.Probability.InhomogeneousPoissonProcess.doubleRate` tests every process
property after changing time with constant positive intensity two. -/
theorem doubleRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} (hN : IsPoissonProcess N 1 P) :
    IsPoissonProcess (fun t ↦ N (2 * t)) 2 P := by
  have h := hN.timeChange (fun _ ↦ (2 : ℝ)) (fun _ _ ↦ by norm_num)
    (fun _ ↦ intervalIntegrable_const)
  have hclock (t : ℝ≥0) :
      (⟨∫ _ in (0 : ℝ)..(t : ℝ), (2 : ℝ),
        intervalIntegral.integral_nonneg t.property (fun _ _ ↦ by norm_num)⟩ : ℝ≥0) =
      (2 : ℝ≥0) * t := by
    apply NNReal.eq
    change (∫ _ in (0 : ℝ)..(t : ℝ), (2 : ℝ)) = 2 * (t : ℝ)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_comm _ _
  dsimp only at h
  simp only [hclock] at h
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro s t hst
  simpa only [mul_tsub] using h.2.2.2 s t hst

/-- `MathlibExtTest.Probability.InhomogeneousPoissonProcess.linearIntensity_increments` tests
an intensity that varies with time, giving quadratic cumulative intensity. -/
theorem linearIntensity_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} (hN : IsPoissonProcess N 1 P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω ↦ N (t ^ 2) ω - N (s ^ 2) ω) (poissonMeasure (t ^ 2 - s ^ 2)) P := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ 2 * u := fun _ hu ↦ mul_nonneg (by norm_num) hu
  have h := hN.timeChange (fun u ↦ 2 * u) hnonneg
    (fun _ ↦ (continuous_const.mul continuous_id).intervalIntegrable _ _)
  have hclock (v : ℝ≥0) :
      (⟨∫ u in (0 : ℝ)..(v : ℝ), 2 * u,
        intervalIntegral.integral_nonneg v.property (fun u hu ↦ hnonneg u hu.1)⟩ : ℝ≥0) =
      (v ^ 2 : ℝ≥0) := by
    apply NNReal.eq
    change (∫ u in (0 : ℝ)..(v : ℝ), 2 * u) = (v : ℝ) ^ 2
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  dsimp only at h
  simpa only [hclock] using h.2.2.2 s t hst

/-- `MathlibExtTest.Probability.InhomogeneousPoissonProcess.plateau_increments` tests a
nontrivial intensity that vanishes on `[0, 1]`, and a positive increment after that plateau. -/
theorem plateau_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} (hN : IsPoissonProcess N 1 P)
    (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ 1) :
    HasLaw (fun ω ↦
      N (Real.toNNReal (∫ u in (0 : ℝ)..(t : ℝ), max 0 (u - 1))) ω -
      N (Real.toNNReal (∫ u in (0 : ℝ)..(s : ℝ), max 0 (u - 1))) ω)
      (poissonMeasure 0) P ∧
    HasLaw (fun ω ↦ N (1 / 2) ω - N 0 ω) (poissonMeasure (1 / 2)) P := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ max 0 (u - 1) := fun _ _ ↦ le_max_left _ _
  have hcont : Continuous (fun u : ℝ ↦ max 0 (u - 1)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  let clock : ℝ≥0 → ℝ≥0 := fun v ↦
    ⟨∫ u in (0 : ℝ)..(v : ℝ), max 0 (u - 1),
      intervalIntegral.integral_nonneg v.property (fun u hu ↦ hnonneg u hu.1)⟩
  have h := hN.timeChange (fun u ↦ max 0 (u - 1)) hnonneg
    (fun _ ↦ hcont.intervalIntegrable _ _)
  have hclock0 (v : ℝ≥0) (hv : v ≤ 1) : clock v = 0 := by
    apply NNReal.eq
    change (∫ u in (0 : ℝ)..(v : ℝ), max 0 (u - 1)) = 0
    calc
      _ = ∫ _ in (0 : ℝ)..(v : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hu_le : u ≤ (v : ℝ) := by
          rcases Set.mem_uIcc.mp hu with hu | hu
          · exact hu.2
          · exact hu.2.trans v.property
        exact max_eq_left (sub_nonpos.mpr (hu_le.trans (NNReal.coe_le_coe.mpr hv)))
      _ = 0 := intervalIntegral.integral_zero
  have h01 : (∫ u in (0 : ℝ)..1, max 0 (u - 1)) = 0 :=
    congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) (hclock0 1 le_rfl)
  have h12 : (∫ u in (1 : ℝ)..2, max 0 (u - 1)) = 1 / 2 := by
    calc
      _ = ∫ u in (1 : ℝ)..2, u - 1 := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
        exact max_eq_right (sub_nonneg.mpr hu.1)
      _ = 1 / 2 := by
        rw [intervalIntegral.integral_sub (f := fun u : ℝ ↦ u) (g := fun _ ↦ (1 : ℝ))
          (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id]
        norm_num [intervalIntegral.integral_const]
  have hclock2 : clock 2 = 1 / 2 := by
    apply NNReal.eq
    change (∫ u in (0 : ℝ)..2, max 0 (u - 1)) = (1 : ℝ) / 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2), h01, h12, zero_add]
  have hreal0 (v : ℝ≥0) (hv : v ≤ 1) :
      Real.toNNReal (∫ u in (0 : ℝ)..(v : ℝ), max 0 (u - 1)) = 0 := by
    have heq := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) (hclock0 v hv)
    change (∫ u in (0 : ℝ)..(v : ℝ), max 0 (u - 1)) = 0 at heq
    rw [heq, Real.toNNReal_zero]
  constructor
  · have hlaw : HasLaw (fun ω ↦ N (clock t) ω - N (clock s) ω)
        (poissonMeasure (clock t - clock s)) P := h.2.2.2 s t hst
    simpa only [hclock0 t ht, hclock0 s (hst.trans ht), hreal0 t ht,
      hreal0 s (hst.trans ht), tsub_self] using hlaw
  · have hlaw : HasLaw (fun ω ↦ N (clock 2) ω - N (clock 1) ω)
        (poissonMeasure (clock 2 - clock 1)) P := h.2.2.2 1 2 (by norm_num)
    simpa only [hclock2, hclock0 1 le_rfl, tsub_zero] using hlaw

end MathlibExtTest.Probability.InhomogeneousPoissonProcess
