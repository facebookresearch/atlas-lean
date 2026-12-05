/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CSP.AllDifferent

/-! # Tests for the ALLDIFFERENT value graph -/

namespace Cslib.Algorithms.Lean.AllDifferent

open BipartiteMatching (maxMatching pairs)

-- Choosing 0 for the first variable would prevent assigning the second; value 2 is isolated.
private def trapDomains (i : Fin 2) : List (Fin 3) :=
  if i = 0 then [0, 1] else [0]

private def trapTuple (i : Fin 2) : Fin 3 := if i = 0 then 1 else 0

private theorem trapTuple_allowed : IsAssignment trapDomains trapTuple := by
  refine ⟨by decide, ?_⟩
  unfold Function.Injective
  decide

example : ∀ i : Fin 2, (i, 2) ∉ valueGraph trapDomains := by
  simp only [mem_valueGraph]
  decide

example : ((assignmentEquivCoveringMatching trapDomains) ⟨trapTuple, trapTuple_allowed⟩).val =
    {(0, 1), (1, 0)} := by
  change assignmentEdges trapTuple = _
  decide

example : (pairs (maxMatching trapDomains)).card = 2 := by decide

example : ∃ f, IsAssignment trapDomains f :=
  (exists_assignment_iff_card_maxMatching trapDomains).mpr (by decide)

-- Both variables have a nonempty domain, but the two domains together contain only one value.
private def hallViolation : Fin 2 → List (Fin 2) := fun _ => [0]

example : (pairs (maxMatching hallViolation)).card = 1 := by decide

example : ¬ ∃ f, IsAssignment hallViolation f := by
  rw [exists_assignment_iff_card_maxMatching]
  decide

-- An empty domain prevents a covering matching even when another variable has two choices.
private def emptyDomain (i : Fin 2) : List (Fin 2) := if i = 0 then [] else [0, 1]

example : ¬ ∃ f, IsAssignment emptyDomain f := by
  rw [exists_assignment_iff_card_maxMatching]
  decide

end Cslib.Algorithms.Lean.AllDifferent
