/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.Cdc42BulkSurface

/-! # Tests for the bulk-surface Cdc42 definitions -/

namespace DomainsTest.Biology.Dynamics.Cdc42BulkSurface

open MeasureTheory Domains.Biology.Dynamics.Cdc42BulkSurface

-- A constant has zero surface Laplacian: all three terms vanish.
example (R c : ℝ) (x : Space) : surfaceLaplacian R (fun _ => c) x = 0 := by
  have h2 : iteratedFDeriv ℝ 2 (fun _ : Space => c) = 0 :=
    iteratedFDeriv_const_of_ne (by norm_num) c
  simp [surfaceLaplacian, h2, InnerProductSpace.laplacian_const]

-- With no cytosolic or membrane Cdc42, the total mass is zero.
example (R t : ℝ) : totalMass R (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) t = 0 := by
  simp [totalMass]

-- A constant has zero Laplacian, so constant fields reduce the model to its reaction terms.
private lemma laplacian_const' (c : ℝ) (x : Space) :
    Laplacian.laplacian (fun _ : Space => c) x = 0 := by
  simp [InnerProductSpace.laplacian_const]

private lemma surfaceLaplacian_const' (R c : ℝ) (x : Space) :
    surfaceLaplacian R (fun _ => c) x = 0 := by
  have h2 : iteratedFDeriv ℝ 2 (fun _ : Space => c) = 0 :=
    iteratedFDeriv_const_of_ne (by norm_num) c
  simp [surfaceLaplacian, h2, InnerProductSpace.laplacian_const]

/-- Unit parameters with membrane capacity `2`. -/
private def unitParameters : Parameters :=
  ⟨1, 1, 1, 1, 1, 1, 2, 1, 1, 1⟩

/-- The dimensionless parameters of `unitParameters`. -/
private def unitDimensionless : DimensionlessParameters :=
  ⟨1, 1, 1, 1, 1, 1, 2⟩

-- The constant state `(G, A, I) = (1, 1, 1/2)` is a positive steady state of the model with
-- unit parameters and `k_max = 2`: `F(1, 1/2) = 0` and `Q(1, 1/2, 1) = 0`.
example : IsSolution unitParameters Set.univ (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1 / 2) where
  contDiffOn_G := contDiffOn_const
  contDiffOn_A := contDiffOn_const
  contDiffOn_I := contDiffOn_const
  bulk t _ x _ := (hasDerivAt_const t (1 : ℝ)).congr_deriv (by rw [laplacian_const']; ring)
  flux t _ x _ := by
    simp [unitParameters, Parameters.influx]; norm_num
  active t _ x _ := (hasDerivAt_const t (1 : ℝ)).congr_deriv (by
    rw [surfaceLaplacian_const']; simp [unitParameters, Parameters.reaction]; norm_num)
  inactive t _ x _ := (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv (by
    rw [surfaceLaplacian_const']
    simp [unitParameters, Parameters.reaction, Parameters.influx]; norm_num)

-- The unit parameters are positive, and their dimensionless parameters are again `1`, with
-- `c_max = 2`.
example : unitParameters.Positive := by
  simp [Parameters.Positive, unitParameters]

example : unitParameters.toDimensionless = unitDimensionless := by
  simp [Parameters.toDimensionless, unitParameters, unitDimensionless]

-- The same constant state solves the dimensionless model with these parameters.
example : IsDimensionlessSolution unitDimensionless Set.univ (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => 1 / 2) where
  contDiffOn_V := contDiffOn_const
  contDiffOn_u := contDiffOn_const
  contDiffOn_v := contDiffOn_const
  bulk τ _ y _ := (hasDerivAt_const τ (1 : ℝ)).congr_deriv (by rw [laplacian_const']; ring)
  flux τ _ y _ := by
    simp [unitDimensionless, DimensionlessParameters.influx]; norm_num
  active τ _ y _ := (hasDerivAt_const τ (1 : ℝ)).congr_deriv (by
    rw [surfaceLaplacian_const']; simp [unitDimensionless, DimensionlessParameters.reaction]
    norm_num)
  inactive τ _ y _ := (hasDerivAt_const τ (1 / 2 : ℝ)).congr_deriv (by
    rw [surfaceLaplacian_const']
    simp [unitDimensionless, DimensionlessParameters.reaction, DimensionlessParameters.influx]
    norm_num)

-- For a constant membrane density `c`, the cytosolic level is `V₀ - 3 c`: the area of the unit
-- sphere is three times the volume of the unit ball.
private lemma cytosolicLevel_const (V₀ c : ℝ) : cytosolicLevel V₀ (fun _ => c) = V₀ - 3 * c := by
  have hpos : volume (Metric.ball (0 : Space) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : Space) one_pos).ne'
  have hfin : volume (Metric.ball (0 : Space) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hr : (volume (Metric.ball (0 : Space) 1)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩
  simp only [cytosolicLevel, integral_const, smul_eq_mul, measureReal_def,
    Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, ENNReal.toReal_mul]
  field_simp
  norm_num
  ring

example (V₀ c : ℝ) : cytosolicLevel V₀ (fun _ => c) = V₀ - 3 * c := cytosolicLevel_const V₀ c

-- With `V₀ = 11/2`, the constant membrane state `(u, v) = (1, 1/2)` solves the reduced model:
-- `f(1, 1/2) = 0`, the cytosolic level is `11/2 - 9/2 = 1` and `q(1, 1/2, 1) = 0`.
example : IsReducedSolution unitDimensionless (11 / 2) Set.univ (fun _ _ => 1)
    (fun _ _ => 1 / 2) where
  contDiffOn_u := contDiffOn_const
  contDiffOn_v := contDiffOn_const
  active τ _ y _ := (hasDerivAt_const τ (1 : ℝ)).congr_deriv (by
    rw [surfaceLaplacian_const']; simp [unitDimensionless, DimensionlessParameters.reaction]
    norm_num)
  inactive τ _ y _ := (hasDerivAt_const τ (1 / 2 : ℝ)).congr_deriv (by
    rw [surfaceLaplacian_const', cytosolicLevel_const]
    simp [unitDimensionless, DimensionlessParameters.reaction, DimensionlessParameters.influx]
    norm_num)

end DomainsTest.Biology.Dynamics.Cdc42BulkSurface
