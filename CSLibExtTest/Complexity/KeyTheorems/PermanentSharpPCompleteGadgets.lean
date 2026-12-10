/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Clause
import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Xor
import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Rule

/-!
# Tests for the gadgets of the permanent's `#P`-hardness

Permanents of small gadget matrices (the all-ones block, the exclusive-or gadget with and without
its ports used, clause chains) and entries of the grid rule `valiantRule` on small formulas.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPCompleteGadgetsTest

open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

-- The all-ones two-vertex block has two cycle covers.
example : pm (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
  simp [pm_fin_expand, pm_fin_zero]

-- A two-vertex matrix without self-loops has only the two-cycle.
example : pm (!![0, 3; 5, 0] : Matrix (Fin 2) (Fin 2) ℤ) = 15 := by
  simp [pm_fin_expand, pm_fin_zero]

-- The exclusive-or gadget: no cover alone, two covers for each of the two ways through it.
example : pm (xorGadget : Matrix (Fin 4) (Fin 4) ℤ) = 0 := pm_xorGadget
example : pm ((xorGadget : Matrix (Fin 4) (Fin 4) ℤ).updateRow 3 (Pi.single 0 1)) = 2 :=
  pm_xorGadget_updateRow_3_0
example : pm ((xorGadget : Matrix (Fin 4) (Fin 4) ℤ).updateRow 0 (Pi.single 0 1)) = 0 :=
  pm_xorGadget_updateRow_0_0

-- A closed clause with one literal: one cover when its edge is unused, none when it is used.
example : pm (chainMat 1 (fun _ => SlotKind.unused) false : Matrix _ _ ℤ) = 1 := by
  rw [pm_chainMat]; decide
example : pm (chainMat 1 (fun _ => SlotKind.used) false : Matrix _ _ ℤ) = 0 := by
  rw [pm_chainMat]; decide

-- The empty clause has no cover, and an empty slot does not satisfy a clause.
example : pm (chainMat 0 (fun _ => SlotKind.empty) false : Matrix _ _ ℤ) = 0 := by
  rw [pm_chainMat]; decide
example : pm (chainMat 2 (fun _ => SlotKind.empty) false : Matrix _ _ ℤ) = 0 := by
  rw [pm_chainMat]; decide

-- In the grid of the one-clause formula `x₀` with ladders of length one (cells of 13
-- vertices), the hub of variable `0` (vertex 13) has no direct edge to the true path vertex
-- of clause row 1 (vertex 40), whose edge is coupled through the gadget, but has an edge to the
-- false path vertex (vertex 41).
example : valiantRule.entry [[some true]] 1 1 1 13 40 = false := by decide
example : valiantRule.entry [[some true]] 1 1 1 13 41 = true := by decide
-- The clause vertex of that cell (vertex 39) has a self-loop but no edge back to the clause
-- head (vertex 26), since its slot is the last.
example : valiantRule.entry [[some true]] 1 1 1 39 39 = true := by decide
example : valiantRule.entry [[some true]] 1 1 1 39 26 = false := by decide

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPCompleteGadgetsTest
