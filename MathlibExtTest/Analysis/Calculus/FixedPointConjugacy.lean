/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.FixedPointConjugacy
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

open FixedPointConjugacy Function

-- At a translated point the two differential maps act as inverses on the very same vector.
example (x w : ℝ) : let e := Equiv.addRight (3 : ℝ)
    fderiv ℝ e.symm (e x) (fderiv ℝ e x w) = w := by
  let e := Equiv.addRight (3 : ℝ)
  obtain ⟨A, ha, hb⟩ := exists_inverse_differentials e (p := x)
    (by change DifferentiableAt ℝ (fun s : ℝ => s + 3) x; fun_prop)
    (by change DifferentiableAt ℝ (fun s : ℝ => s - 3) (e x); fun_prop)
  change fderiv ℝ e.symm (e x) (fderiv ℝ e x w) = w
  rw [← ha, ← hb]; exact A.symm_apply_apply w

-- A coordinate swap exchanges the horizontal and vertical projections: the corresponding
-- derivatives are similar, even though they are different maps in these coordinates.
example : let e := Equiv.prodComm ℝ ℝ
    let u := fun x : ℝ × ℝ => (x.1, (0 : ℝ))
    let v := fun x : ℝ × ℝ => ((0 : ℝ), x.2)
    ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = fderiv ℝ e 0 ∧
      A.toLinearEquiv.conj (fderiv ℝ u 0).toLinearMap = (fderiv ℝ v (e 0)).toLinearMap := by
  let e := Equiv.prodComm ℝ ℝ
  let u := fun x : ℝ × ℝ => (x.1, (0 : ℝ))
  let v := fun x : ℝ × ℝ => ((0 : ℝ), x.2)
  have hc : Semiconj e u v := fun _ => rfl
  have he : Differentiable ℝ e := by
    change Differentiable ℝ (fun z : ℝ × ℝ => (z.2, z.1)); fun_prop
  have hi : Differentiable ℝ e.symm := by
    change Differentiable ℝ (fun z : ℝ × ℝ => (z.2, z.1)); fun_prop
  have hv : Differentiable ℝ v := by dsimp [v]; fun_prop
  exact (return_derivative_similarity e hc (k := 1) (p := (0 : ℝ × ℝ)) rfl (he _) (hi _) (hv _)).2

-- The reflection t ↦ −t fixes 1 only after two iterations. Translation by 1 changes it into
-- t ↦ 2−t. Compare the characteristic polynomial and determinant at the return, not at a fixed
-- point of either one-step map.
example : let u := fun t : ℝ => -t
    let v := fun t : ℝ => 2 - t
    (fderiv ℝ v^[2] 2).toLinearMap.charpoly = (fderiv ℝ u^[2] 1).toLinearMap.charpoly ∧
      (fderiv ℝ v^[2] 2).toLinearMap.det = (fderiv ℝ u^[2] 1).toLinearMap.det := by
  let u := fun t : ℝ => -t
  let v := fun t : ℝ => 2 - t
  let e := Equiv.addRight (1 : ℝ)
  have hc : Semiconj e u v := by intro x; change -x + 1 = 2 - (x + 1); ring
  have hu : u^[2] 1 = 1 := by norm_num [u, iterate_succ_apply]
  have he : Differentiable ℝ e := by change Differentiable ℝ (fun s : ℝ => s + 1); fun_prop
  have hi : Differentiable ℝ e.symm := by change Differentiable ℝ (fun s : ℝ => s - 1); fun_prop
  have hv : Differentiable ℝ v := by dsimp [v]; fun_prop
  have hh := return_charpoly_det e hc hu (he 1) (hi _) (hv.iterate 2 _)
  simpa only [show e 1 = 2 by norm_num [e]] using hh

-- The Euclidean fixed-point theorem also handles a singular fixed point, not only invertible g.
example (a : Fin 2 → ℝ) : let e := Equiv.addRight a
    let g := fun _ : Fin 2 → ℝ => a
    (fderiv ℝ g a).toLinearMap.det = (fderiv ℝ (e.symm ∘ g ∘ e) 0).toLinearMap.det := by
  let e := Equiv.addRight a
  have he : Differentiable ℝ e := by change Differentiable ℝ (fun s => s + a); fun_prop
  have hi : Differentiable ℝ e.symm := by change Differentiable ℝ (fun s => s - a); fun_prop
  have hz : e 0 = a := zero_add a
  simpa only [hz] using fixed_point_jacobian e he hi (g := fun _ => a) (p := 0)
    (differentiableAt_const _) hz.symm
