/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Baire.CompleteMetrizable
import MathlibExt.Topology.BaireOneContinuityPoints

/-! # Regression tests for Baire-one continuity points -/

open Filter Set
open scoped Topology

private noncomputable def jump (x : ℝ) : ℝ := if 0 < x then 1 else 0

private theorem jump_isBaireOne : IsBaireOne jump := by
  let u (n : ℕ) (x : ℝ) := min 1 (((n : ℝ) + 1) * max x 0)
  refine ⟨u, fun n ↦ continuous_const.min (continuous_const.mul
    (continuous_id.max continuous_const)), fun x ↦ ?_⟩
  by_cases hx : 0 < x
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : 1 / x ≤ (n : ℝ) + 1 :=
      hN.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
    have hmul := (div_le_iff₀ hx).mp hle
    simp [jump, hx, u, max_eq_left hx.le, min_eq_left hmul]
  · simp [jump, hx, u, max_eq_right (le_of_not_gt hx)]

private theorem jump_not_continuousAt_zero : ¬ ContinuousAt jump 0 := by
  intro hc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  have hy : 0 < δ / 2 := half_pos hδ
  have hnear : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy]
    exact half_lt_self hδ
  have hfar := hδ' hnear
  norm_num [jump, hy, Real.dist_eq] at hfar

private theorem jump_continuity_points : {x | ContinuousAt jump x} = ({0} : Set ℝ)ᶜ := by
  ext x
  change ContinuousAt jump x ↔ x ≠ 0
  refine ⟨fun h hx ↦ jump_not_continuousAt_zero (hx ▸ h), fun hx ↦ ?_⟩
  rcases lt_or_gt_of_ne hx with hx | hx
  · have hlocal : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 x] jump := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hy' : ¬ 0 < y := not_lt.mpr (le_of_lt hy)
      simp [jump, hy']
    exact continuousAt_const.congr hlocal
  · have hlocal : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 x] jump := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [jump, show 0 < y from hy]
    exact continuousAt_const.congr hlocal

-- The ambient continuity set is dense without containing the jump point.
example : Dense ({0} : Set ℝ)ᶜ ∧ IsGδ ({0} : Set ℝ)ᶜ := by
  rw [← jump_continuity_points]
  exact jump_isBaireOne.dense_isGdelta_setOf_continuousAt

-- A bounded interval exercises the proper-open-set case with a nonconstant derivative.
example :
    Dense {x : Ioo (0 : ℝ) 1 | ContinuousAt (fun y : Ioo (0 : ℝ) 1 ↦ (y : ℝ) + y) x} ∧
      IsGδ {x : Ioo (0 : ℝ) 1 | ContinuousAt (fun y : Ioo (0 : ℝ) 1 ↦ (y : ℝ) + y) x} := by
  refine dense_isGdelta_setOf_continuousAt_of_hasDerivAt_on_open
    (s := Ioo (0 : ℝ) 1) (g := fun x : ℝ ↦ x * x) (d := fun x : ℝ ↦ x + x) isOpen_Ioo ?_
  intro x _
  simpa only [Pi.mul_def, one_mul, mul_one] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)

-- The whole line also works, where the distance to the empty complement is not a positive bound.
example :
    Dense {x : (univ : Set ℝ) | ContinuousAt (fun _ : (univ : Set ℝ) ↦ (1 : ℝ)) x} ∧
      IsGδ {x : (univ : Set ℝ) | ContinuousAt (fun _ : (univ : Set ℝ) ↦ (1 : ℝ)) x} :=
  dense_isGdelta_setOf_continuousAt_of_hasDerivAt_on_open (g := id) isOpen_univ
    (fun x _ ↦ hasDerivAt_id x)
