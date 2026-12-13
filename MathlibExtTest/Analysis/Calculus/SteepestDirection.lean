/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SteepestDirection
import Mathlib.Analysis.Calculus.FDeriv.Linear

open SteepestDirection Set
open scoped Gradient

private lemma gradient_id_zero : ∇ (id : ℝ → ℝ) 0 = 1 := by
  rw [gradient_eq_deriv, (hasDerivAt_id (0 : ℝ)).deriv]; rfl

-- Moving in the opposite direction to the unit gradient costs two units of directional growth.
example : (1 : ℝ) - lineDeriv ℝ id 0 (-1) = 2 := by
  have H := norm_gradient_sub_lineDeriv_eq (f := id) (x := (0 : ℝ)) differentiableAt_id
    (u := -1) (by norm_num)
  norm_num [gradient_id_zero, Real.norm_eq_abs] at H
  exact H

-- For a nonzero gradient the forward implication pins down a maximizing unit direction.
example (u : ℝ) (hu : ‖u‖ = 1) (h : lineDeriv ℝ id 0 u = 1) : u = 1 := by
  have H := (lineDeriv_eq_norm_gradient_iff (f := id) (x := (0 : ℝ)) differentiableAt_id hu).mp
    (by simpa [gradient_id_zero] using h)
  simpa [gradient_id_zero] using H

-- At a critical point every unit direction attains the zero maximum.
example : lineDeriv ℝ (fun _ : ℝ => (3 : ℝ)) 0 (-1) = 0 := by
  have H := (lineDeriv_eq_norm_gradient_iff (x := (0 : ℝ)) (u := -1)
    (differentiableAt_const (3 : ℝ)) (by norm_num)).mpr (Or.inl (gradient_fun_const _ _))
  simpa using H

-- The first coordinate functional on the plane has maximum signed directional derivative one.
example (x : EuclideanSpace ℝ (Fin 2)) : IsGreatest
    ((lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => y 0) x) '' {u | ‖u‖ = 1}) 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v
  have hL : HasGradientAt L v x := (hasGradientAt_iff_hasFDerivAt).mpr L.hasFDerivAt
  have hn : ‖v‖ = 1 := by simp [v]
  have hv : v ≠ 0 := by intro h; simp [h] at hn
  have H := (isGreatest_unit_lineDeriv hL.differentiableAt (hL.gradient ▸ hv)).1
  have heq : (L : EuclideanSpace ℝ (Fin 2) → ℝ) = fun y => y 0 := by
    funext y
    simp [L, v, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [hL.gradient, hn] at H
  rwa [heq] at H
