/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.GlobalUnivalenceNewton

/-! A test for the Newton-type local existence lemma: the identity map, whose Jacobian is
invertible everywhere, has a zero of every small perturbation `x ↦ x + e • x` near its own zero
`0`. -/

open Matrix MetaMathlibExt

namespace MathlibExtTest.Analysis.Calculus.GlobalUnivalenceNewton

example :
    ∃ r ∈ Set.Ioc (0:ℝ) 1, ∃ eps0 > 0, Metric.closedBall (0 : Fin 2 → ℝ) r ⊆ Set.univ ∧
      ∀ e : ℝ, |e| ≤ eps0 → ∃ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) r, id x + e • x = 0 := by
  apply exists_zero_near_of_nondegenerate isOpen_univ (Set.mem_univ 0)
    (fun x _ => differentiableAt_id) rfl _ 1 one_pos
  have heq : jacobianMatrix (id : (Fin 2 → ℝ) → Fin 2 → ℝ) 0 = 1 := by
    funext i j
    rw [jacobianMatrix_apply_of_differentiableAt id 0 differentiableAt_id, fderiv_id]
    simp only [ContinuousLinearMap.id_apply, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [heq, Matrix.det_one]
  exact isUnit_one

end MathlibExtTest.Analysis.Calculus.GlobalUnivalenceNewton
