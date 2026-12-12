/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.ImplicitCofactor
import Mathlib.Analysis.Calculus.Deriv.Mul

open Matrix Filter
open scoped ContDiff Topology

-- Vary the first equation of a two-dimensional identity system. Its first coordinate
-- responds and its second does not, although both are on the same smooth branch.
example : ∃ g : ℝ → Fin 2 → ℝ, g 0 = 0 ∧ deriv (fun t => g t 0) 0 ≠ 0 ∧
    deriv (fun t => g t 1) 0 = 0 := by
  let e : Fin 2 → ℝ := Pi.single 0 1
  let F (z : ℝ × (Fin 2 → ℝ)) := z.2 + z.1 • e
  have hs : ContDiffAt ℝ ∞ F (0, 0) := by dsimp [F]; fun_prop
  have ht : HasDerivAt (fun t => F (t, 0)) e 0 := by
    simpa [F] using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hA : (fderiv ℝ (fun x => F (0, x)) 0).toLinearMap.toMatrix' = 1 := by simp [F]
  obtain ⟨g, hg, _, _, _, h⟩ := hs.exists_implicit_deriv_eq_zero_iff_minor (by simp) 0 one_ne_zero ht
    (by rw [hA, det_one]; exact one_ne_zero)
  refine ⟨g, hg, ?_, ?_⟩
  · intro hz
    have hbad := (h 0).mp hz
    rw [hA, det_fin_one] at hbad
    norm_num [submatrix_apply, one_apply, Fin.succAbove] at hbad
  · apply (h 1).mpr
    rw [hA, det_fin_one]
    norm_num [submatrix_apply, one_apply, Fin.succAbove]

-- In x - t = 0, x - y = 0, the explicit output y(t) = t responds to input in row 0.
-- Deleting row 0, column 1 gives [1]; reversing those indices would give [0].
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, -1]
    let minor := fun (p j : Fin 2) => (A.submatrix p.succAbove j.succAbove).det
    minor 0 1 = 1 ∧ minor 1 0 = 0 ∧ ∃ g : ℝ → Fin 2 → ℝ,
      deriv (fun t => g t 1) 0 = 1 ∧ (deriv (fun t => g t 1) 0 = 0 ↔ minor 0 1 = 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, -1]
  let L := A.toLin'.toContinuousLinearMap
  let e : Fin 2 → ℝ := Pi.single 0 (-1)
  let F (z : ℝ × (Fin 2 → ℝ)) := L z.2 + z.1 • e
  have hs : ContDiffAt ℝ ∞ F (0, 0) := by dsimp only [F]; fun_prop
  have ht : HasDerivAt (fun t => F (t, 0)) e 0 := by
    simpa [F] using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hA : (fderiv ℝ (fun y => F (0, y)) 0).toLinearMap.toMatrix' = A := by
    have h : (fun y => F (0, y)) = L := by funext y; simp [F]
    rw [h, L.hasFDerivAt.fderiv]
    exact LinearMap.toMatrix'_toLin' A
  obtain ⟨g, _, _, _, hroot, hcrit⟩ := hs.exists_implicit_deriv_eq_zero_iff_minor (by simp) 0
    (by norm_num : (-1 : ℝ) ≠ 0) ht (by
      rw [hA]
      change Matrix.det !![(1 : ℝ), 0; 1, -1] ≠ 0
      rw [Matrix.det_fin_two_of]
      norm_num)
  have hsol : (fun t => g t 1) =ᶠ[𝓝 0] id := by
    filter_upwards [hroot] with t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change (A *ᵥ g t) 0 + t * e 0 = (A *ᵥ 0) 0 + 0 * e 0 at h0
    change (A *ᵥ g t) 1 + t * e 1 = (A *ᵥ 0) 1 + 0 * e 1 at h1
    simp [A, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    change g t 1 = t
    linarith
  refine ⟨?_, ?_, g, ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hsol).deriv, ?_⟩
  · norm_num [det_fin_one, submatrix_apply, Fin.succAbove]
  · norm_num [det_fin_one, submatrix_apply, Fin.succAbove]
  · simpa only [hA] using hcrit 1
