/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.CoordinateLipschitz
import MathlibExt.Analysis.Calculus.CubicOverSumSquaresPartialsBounded

open CoordinateLipschitz Function
open scoped NNReal

-- A single active coordinate attains the estimate with constant one.
example (x y : Fin 1 → ℝ) : dist (x 0) (y 0) ≤ ∑ i, (1 : ℝ) * dist (x i) (y i) := by
  apply dist_le_sum_of_bounded_coordinate_derivs (f := fun z => z 0) (M := fun _ => 1)
  · intro z i; fin_cases i; simp
  · intro z i t; fin_cases i; simp

-- With no coordinates there is no variation, and the sum of Lipschitz constants is zero.
example : LipschitzWith 0 (fun _ : Fin 0 → ℝ => (7 : ℝ)) := by
  have H := lipschitzWith_sum_of_bounded_coordinate_derivs (f := fun _ : Fin 0 → ℝ => (7 : ℝ))
    (M := fun _ => 1) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at H
  exact H

-- This rational example has bounded slice derivatives but no total derivative at the origin.
private noncomputable def cubic (p : ℝ × ℝ) := p.1 ^ 3 / (p.1 ^ 2 + p.2 ^ 2)

example : Continuous cubic := by
  have h :=
    MathlibExt.Analysis.Calculus.CubicOverSumSquaresPartialsBounded.exists_hasDerivAt_partials_bounded
    (f := cubic) (by norm_num [cubic]) (fun p _ => rfl)
  apply continuous_of_bounded_planar_partials (C := 9 / 8)
  · intro y x; obtain ⟨d, hd, -⟩ := (h x y).1; exact hd.differentiableAt
  · intro x y; obtain ⟨d, hd, -⟩ := (h x y).2; exact hd.differentiableAt
  · intro x y; obtain ⟨d, hd, hd₀, hM⟩ := (h x y).1; simpa [hd.deriv, abs_of_nonneg hd₀] using hM
  · intro x y; obtain ⟨d, hd, hM⟩ := (h x y).2; rw [hd.deriv]; linarith
