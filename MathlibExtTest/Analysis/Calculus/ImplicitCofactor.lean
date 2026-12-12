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
  let e := Pi.single (0 : Fin 2) (1 : ℝ)
  let F (z : ℝ × (Fin 2 → ℝ)) := z.2 + z.1 • e
  have hs : ContDiffAt ℝ ∞ F (0, 0) := by dsimp [F]; fun_prop
  have ht : HasDerivAt (fun t => F (t, 0)) e 0 := by
    simpa [F] using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hA : (fderiv ℝ (fun x => F (0, x)) 0).toLinearMap.toMatrix' = 1 := by simp [F]
  obtain ⟨g, hg, _, _, _, h⟩ := hs.exists_implicit_deriv_eq_zero_iff_minor 0 one_ne_zero ht
    (by rw [hA, det_one]; exact one_ne_zero)
  refine ⟨g, hg, ?_, ?_⟩
  · intro hz
    have hbad := (h 0).mp hz
    rw [hA, det_fin_one] at hbad
    norm_num [submatrix_apply, one_apply, Fin.succAbove] at hbad
  · apply (h 1).mpr
    rw [hA, det_fin_one]
    norm_num [submatrix_apply, one_apply, Fin.succAbove]
