/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExt.Analysis.Convex.LPDuality

open Matrix

/-! ### Reindexed strong duality on index types other than `Fin` -/

-- `max 3x` subject to `x ≤ 2` has value `6`; the bounds below come from the constraints, not
-- from the duality theorem, so the common value is pinned to `6`.
example : ∃ x : Unit → ℝ, ∃ y : Unit → ℝ, (fun _ => (3 : ℝ)) ⬝ᵥ x = 6 ∧
    (fun _ => (2 : ℝ)) ⬝ᵥ y = 6 := by
  obtain ⟨x, y, hx, hAx, hy, hAty, hobj⟩ :=
    strong_linear_programming_duality_of_fintype
      (1 : Matrix Unit Unit ℝ) (fun _ => 2) (fun _ => 3)
      ⟨0, fun _ => le_rfl, fun _ => by simp⟩
      ⟨6, fun x _ hAx => by
        have := hAx ()
        simp [dotProduct] at this ⊢
        linarith⟩
  have hx1 := hAx ()
  have hy1 := hAty ()
  refine ⟨x, y, ?_, ?_⟩ <;> simp [dotProduct] at hx1 hy1 hobj ⊢ <;> linarith

-- Rows indexed by a sum type: `x ≤ 1` and `x ≤ 2` with objective `x`, dual point `(1, 0)`.
example (x : Unit → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ r, ((Matrix.of fun (_ : Unit ⊕ Unit) (_ : Unit) => (1 : ℝ)) *ᵥ x) r ≤
      Sum.elim (fun _ => 1) (fun _ => 2) r) :
    (fun _ => (1 : ℝ)) ⬝ᵥ x ≤ 1 := by
  have h := weak_linear_programming_duality_of_fintype
    (Matrix.of fun (_ : Unit ⊕ Unit) (_ : Unit) => (1 : ℝ)) (Sum.elim (fun _ => 1) (fun _ => 2))
    (fun _ => (1 : ℝ)) hx hAx (y := Sum.elim (fun _ => 1) (fun _ => 0))
    (fun r => by cases r <;> norm_num) (fun k => by simp [mulVec, dotProduct])
  simpa [dotProduct] using h

#print axioms weak_linear_programming_duality_of_fintype
#print axioms strong_linear_programming_duality_of_fintype

end MathlibExt.Analysis.Convex.LPDuality
