/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.ModelTheory.UnaryNegationLocality

open FirstOrder UnaryNegation

local instance : Language.empty.Structure Bool := Language.emptyStructure

private def assignment (unused : Bool) : Fin 2 → Bool := ![false, unused]

private abbrev existsEqual : Formula Language.empty 0 2 := .ex (.equal 0 2)

-- The existential hides slot 2, and the body never reads old slot 1.
example : existsEqual.Realize Fin.elim0 (assignment false) ↔
    existsEqual.Realize Fin.elim0 (assignment true) := by
  apply Formula.realize_iff_of_eqOn_freeVars
  intro k hk
  change k.castSucc = (0 : Fin 3) ∨ k.castSucc = (2 : Fin 3) at hk
  have hval : k.val = 0 := by
    rcases hk with h | h
    · exact congrArg Fin.val h
    · exact (ne_of_lt k.isLt (congrArg Fin.val h)).elim
  have hzero : k = 0 := Fin.ext hval
  subst k
  rfl

private abbrev fixedQuery : Formula Language.empty 1 2 := .lfp (.pred 0 0) 0

private def selectFalse (_ : Fin 1) : Set Bool := {false}

-- The body reads an outer predicate, but only the argument slot in the outer element assignment.
example : fixedQuery.Realize selectFalse (assignment false) ↔
    fixedQuery.Realize selectFalse (assignment true) := by
  apply Formula.realize_iff_of_eqOn_freeVars
  intro k hk
  have hzero : k = 0 := hk
  subst k
  rfl
