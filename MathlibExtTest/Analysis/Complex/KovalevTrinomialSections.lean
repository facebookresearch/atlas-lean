/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.KovalevTrinomialSections
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace KovalevTrinomialSectionsTest
open Complex Finset Filter
open scoped Topology

-- Use the actual normalized square root, not merely a sequence obeying the recurrence.
private noncomputable def branch (z : ℂ) := Complex.sqrt (1 + z + z ^ 2)

private theorem at_zero : AnalyticAt ℂ branch 0 := by
  let p (z : ℂ) := 1 + z + z ^ 2
  have pc : Continuous p := by dsimp [p]; fun_prop
  let S := p ⁻¹' slitPlane
  have op : IsOpen S := isOpen_slitPlane.preimage pc
  have df : DifferentiableOn ℂ branch S := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact (Complex.hasDerivAt_sqrt hz).differentiableAt.comp z (by dsimp [p]; fun_prop)
  apply df.analyticAt; apply op.mem_nhds; simp [S,p]

private lemma square (z : ℂ) : branch z ^ 2 = 1 + z + z ^ 2 := by
  rw [branch, Complex.sqrt, ← cpow_nat_mul]; norm_num

private theorem coeffs (k : ℕ) : iteratedDeriv k branch 0 / (k.factorial : ℂ) =
    (trinomialSqrtCoeff k : ℂ) :=
  (kovalev_trinomial_sections at_zero (by simp [branch]) (Eventually.of_forall square)).1 k

-- At order three the negative coefficient matters for the value on the unit circle.
example : (∑ k ∈ range 4, iteratedDeriv k branch 0 / (k.factorial : ℂ) * I ^ k) =
    5 / 8 + (11 / 16) * I := by
  simp_rw [coeffs]; norm_num [sum_range_succ, trinomialSqrtCoeff, pow_succ]; ring

-- Degree 0, 1 and 2 at the negative real endpoint give 1, 1/2 and 7/8.
example : let t := fun n : ℕ ↦ ∑ k ∈ range (n + 1), (trinomialSqrtCoeff k : ℝ) * (-1) ^ k
    t 0 = 1 ∧ t 1 = 1 / 2 ∧ t 2 = 7 / 8 := by
  norm_num [sum_range_succ, trinomialSqrtCoeff]

-- The same conclusion applies on the boundary, including at exp(2πi/3).
example (n : ℕ) : (∑ k ∈ range (n + 1), iteratedDeriv k branch 0 / (k.factorial : ℂ) *
    exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) ^ k) ≠ 0 := by
  apply (kovalev_trinomial_sections at_zero (by simp [branch])
    (Eventually.of_forall square)).2
  exact (norm_exp_ofReal_mul_I _).le

end KovalevTrinomialSectionsTest
