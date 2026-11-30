/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SubsphereRegressionModel
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Concrete checks of the affine tests and fixed-horizon execution. -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.SubsphereRegression
open scoped ENNReal RealInnerProductSpace

noncomputable section

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def axis (i : Fin 2) : E₂ := EuclideanSpace.single i 1

private theorem norm_axis (i : Fin 2) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

-- The horizontal line, with vertical center (0, a).
private def horizontal (a r : ℝ) (hr : 0 < r) (h : a ^ 2 + r ^ 2 = 1) : AffineTest 2 1 where
  space := ℝ ∙ axis 0
  dimension := finrank_span_singleton (v := axis 0) (by
    intro hzero
    have hnorm := norm_axis 0
    simp [hzero] at hnorm)
  center := a • axis 1
  perpendicular := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
      axis, EuclideanSpace.inner_single_left, axis, EuclideanSpace.single, PiLp.single_apply]
    simp
  radius := r
  radius_pos := hr
  norm_center_sq_add_radius_sq := by simpa [norm_smul, norm_axis, Real.norm_eq_abs, sq_abs] using h

private def centered : AffineTest 2 1 := horizontal 0 1 (by norm_num) (by norm_num)
private def shifted : AffineTest 2 1 := horizontal (4 / 5) (3 / 5) (by norm_num) (by norm_num)

private def positivePoint (A : AffineTest 2 1) (ha : axis 0 ∈ A.space) :
    Metric.sphere (0 : A.space) 1 :=
  ⟨⟨axis 0, ha⟩, mem_sphere_zero_iff_norm.mpr (norm_axis 0)⟩

private def negativePoint (A : AffineTest 2 1) (ha : axis 0 ∈ A.space) :
    Metric.sphere (0 : A.space) 1 :=
  ⟨⟨-axis 0, A.space.neg_mem ha⟩, mem_sphere_zero_iff_norm.mpr (by
    change ‖-axis 0‖ = 1
    rw [norm_neg, norm_axis])⟩

private theorem centered_axis : axis 0 ∈ centered.space := Submodule.mem_span_singleton_self _
private theorem shifted_axis : axis 0 ∈ shifted.space := Submodule.mem_span_singleton_self _

-- The centered test has endpoints (1, 0) and (-1, 0).
example : (centered.point (positivePoint centered centered_axis) : E₂) = axis 0 := by
  rw [AffineTest.coe_point]
  change (0 : ℝ) • axis 1 + (1 : ℝ) • axis 0 = _
  simp

example : (centered.point (negativePoint centered centered_axis) : E₂) = -axis 0 := by
  rw [AffineTest.coe_point]
  change (0 : ℝ) • axis 1 + (1 : ℝ) • -axis 0 = _
  simp

-- This endpoint is (3/5, 4/5): neither discarding the center nor using unit radius works.
example : (shifted.point (positivePoint shifted shifted_axis) : E₂) 0 = 3 / 5 ∧
    (shifted.point (positivePoint shifted shifted_axis) : E₂) 1 = 4 / 5 := by
  rw [AffineTest.coe_point]
  change ((4 / 5 : ℝ) • axis 1 + (3 / 5 : ℝ) • axis 0) 0 = 3 / 5 ∧
    ((4 / 5 : ℝ) • axis 1 + (3 / 5 : ℝ) • axis 0) 1 = 4 / 5
  simp [axis, EuclideanSpace.single]

-- The translated law is supported on height 4/5, not on the original horizontal line.
example : shifted.law {z | (z.val : E₂) 1 = 4 / 5} = 1 := by
  let S : Set (Metric.sphere (0 : E₂) 1) := {z | (z.val : E₂) 1 = 4 / 5}
  have hS : MeasurableSet S :=
    (isClosed_eq ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
      continuous_const).measurableSet
  have hp : shifted.point ⁻¹' S = univ := by
    apply eq_univ_of_forall
    intro u
    change ((shifted.point u).val : E₂) 1 = 4 / 5
    rw [AffineTest.coe_point]
    have hu : (u.val : E₂) ∈ ℝ ∙ axis 0 := u.val.property
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
    change ((4 / 5 : ℝ) • axis 1 + (3 / 5 : ℝ) • (u.val : E₂)) 1 = 4 / 5
    rw [← ha]
    simp [axis, EuclideanSpace.single]
  calc shifted.law S = shifted.law univ := by
        rw [shifted.law_apply hS, shifted.law_apply MeasurableSet.univ, hp, preimage_univ]
    _ = 1 := (shifted.isProbabilityMeasure_law (by decide)).measure_univ

-- Normalized spherical volume integrates the constant 1 to 1. Among horizontal and all other
-- line tests, no radius exceeds 1, and the centered horizontal test attains radius 1.
example : radiusWeightedFunctional (d := 2) 1 (fun _ ↦ 1) = 1 := by
  have hmean (A : AffineTest 2 1) : A.lowerMean (fun _ ↦ 1) = 1 := by
    have := A.isProbabilityMeasure_law (by decide)
    rw [A.lowerMean_eq_lintegral_law measurable_const, lintegral_const]
    simp
  apply le_antisymm
  · apply radiusWeightedFunctional_le_iff.mpr
    intro A
    rw [hmean, mul_one]
    have hr : A.radius ≤ 1 := by nlinarith [A.norm_center_sq_add_radius_sq, sq_nonneg ‖A.center‖]
    exact ENNReal.rpow_le_one (by simpa using ENNReal.ofReal_le_ofReal hr) (by norm_num)
  · have h := (radiusWeightedFunctional_le_iff (d := 2) (n := 1) (g := fun _ ↦ 1)).mp
      le_rfl centered
    rw [hmean, mul_one] at h
    change (ENNReal.ofReal 1) ^ ((2 : ℝ) / 16) ≤ _ at h
    simpa using h

-- No direction at all lives on the unit sphere of the zero subspace, even for the integrand 1.
example : radiusWeightedFunctional (d := 2) 0 (fun _ ↦ 1) = 0 := by
  apply le_antisymm _ bot_le
  apply radiusWeightedFunctional_le_iff.mpr
  intro A
  simp [A.lowerMean_eq_lintegral_law measurable_const, A.law_eq_zero]

-- There is no 3-plane in ℝ²; an empty family of tests contributes zero.
example : radiusWeightedFunctional (d := 2) 3 (fun _ ↦ 1) = 0 := by
  apply le_antisymm _ bot_le
  apply radiusWeightedFunctional_le_iff.mpr
  intro A
  have h := A.space.finrank_le
  simp [A.dimension, finrank_euclideanSpace] at h

-- The empty array has mass 1. A two-row rectangle with the same interval in both coordinates
-- has the square of the one-row mass, not the probability of one shared row.
example : FixedStream.rowsLaw ℝ 0 univ = 1 := by
  rw [← Set.pi_univ (s := Set.univ), FixedStream.rowsLaw_pi]
  simp

example : FixedStream.rowsLaw ℝ 2 (univ.pi fun _ ↦ Icc (-1) 1) =
    (stdGaussian ℝ (Icc (-1) 1)) ^ 2 := by
  rw [FixedStream.rowsLaw_pi]
  simp

private def trigger (t : ℕ) : ℝ × ℝ := if t = 1 then (2, 6) else (5, 15)

private def timed : FixedStream ℝ Bool 2 where
  initial := PMF.pure true
  transition t q obs := by
    classical
    exact if obs ∈ ({trigger t} : Set (ℝ × ℝ)) then PMF.pure (!q) else PMF.pure q
  output q := Measure.dirac (cond q 1 0)
  output_probability _ := inferInstance

private def twoRows : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5

example : timed.BorelRules := by
  classical
  apply timed.borelRules_iff.mpr
  intro t q a
  simp only [timed, apply_ite (fun p : PMF Bool ↦ p a)]
  exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const

-- At signal 3, the labels are 6 and 15. Starting at true, both rows flip the state.
example : timed.run 3 twoRows 1 = PMF.pure false := by
  rw [timed.run_succ 3 twoRows 0 (by decide), timed.run_zero, timed, PMF.pure_bind]
  norm_num [twoRows, trigger, real_inner_comm, RCLike.inner_apply]

private theorem terminal_timed : timed.run 3 twoRows 2 = PMF.pure true := by
  rw [timed.run_succ 3 twoRows 1 (by decide), timed.run_succ 3 twoRows 0 (by decide),
    timed.run_zero, timed, PMF.pure_bind]
  norm_num [twoRows, trigger, real_inner_comm, RCLike.inner_apply, PMF.pure_bind]

example : timed.run 3 twoRows 3 = PMF.pure true := by
  rw [timed.run_succ_of_le 3 twoRows (by decide), terminal_timed]

private def singleRow : Fin 1 → ℝ := fun _ ↦ 2

-- Both suffixes restart at false. At offset 0 the row flips the state; at offset 1 it does not.
example : (timed.suffix 1 1 false).run 3 singleRow 0 = PMF.pure false := by
  rw [FixedStream.run_zero, FixedStream.suffix_initial]

private theorem one_row_flips : (timed.suffix 0 1 false).run 3 singleRow 1 = PMF.pure true := by
  rw [FixedStream.run_succ _ _ _ 0 (by decide), FixedStream.run_zero, FixedStream.suffix_initial,
    PMF.pure_bind, FixedStream.suffix_transition]
  norm_num [timed, singleRow, trigger, real_inner_comm, RCLike.inner_apply]

-- Reading this row gives output 1, although the initial state would have emitted 0.
example : (timed.suffix 0 1 false).outputLaw 3 singleRow {1} = 1 := by
  rw [FixedStream.outputLaw_apply _ _ _ (measurableSet_singleton _), one_row_flips,
    Fintype.sum_bool, FixedStream.suffix_output, FixedStream.suffix_output]
  simp [timed, PMF.pure_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]

example : (timed.suffix 1 1 false).run 3 singleRow 1 = PMF.pure false := by
  rw [FixedStream.run_succ _ _ _ 0 (by decide), FixedStream.run_zero, FixedStream.suffix_initial,
    PMF.pure_bind, FixedStream.suffix_transition]
  norm_num [timed, singleRow, trigger]

-- Dirac mass at zero is a valid ambient output, but fails angular unit concentration.
example : ¬ timed.UnitConcentrated := by
  intro h
  have hf := (timed.unitConcentrated_iff.mp h) false
  have hs : MeasurableSet {y : ℝ | ‖y‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  change Measure.dirac (0 : ℝ) {y : ℝ | ‖y‖ = 1} = 1 at hf
  rw [Measure.dirac_apply' _ hs] at hf
  simp at hf

private def coin : PMF Bool :=
  PMF.ofFintype (fun q ↦ cond q (3 / 4) (1 / 4)) (by
    rw [Fintype.sum_bool]
    change (3 : ℝ≥0∞) / 4 + 1 / 4 = 1
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by simp))

private def mixed : FixedStream ℝ Bool 1 where
  initial := coin
  transition _ q _ := PMF.pure q
  output q := Measure.dirac (cond q 1 0)
  output_probability _ := inferInstance

-- Both states survive the identity transition. The 0 event receives only the false state's
-- quarter of the mass, the 1 event only the true state's three quarters.
private theorem run_mixed : mixed.run 3 singleRow 1 = coin := by
  rw [mixed.run_succ 3 singleRow 0 (by decide), mixed.run_zero]
  exact PMF.bind_pure _

example : mixed.outputLaw 3 singleRow {0} = 1 / 4 := by
  rw [mixed.outputLaw_apply 3 singleRow (measurableSet_singleton _), run_mixed, Fintype.sum_bool]
  simp [mixed, coin, PMF.ofFintype_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]

example : mixed.outputLaw 3 singleRow {1} = 3 / 4 := by
  rw [mixed.outputLaw_apply 3 singleRow (measurableSet_singleton _), run_mixed, Fintype.sum_bool]
  simp [mixed, coin, PMF.ofFintype_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]

-- The zero-row suffix emits the output at its specified state, without reading a row.
example : (timed.suffix 2 0 false).outputLaw 3 Fin.elim0 {0} = 1 := by
  rw [FixedStream.outputLaw_apply _ _ _ (measurableSet_singleton _), FixedStream.run_zero,
    FixedStream.suffix_initial, Fintype.sum_bool, FixedStream.suffix_output, FixedStream.suffix_output]
  simp [timed, PMF.pure_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
