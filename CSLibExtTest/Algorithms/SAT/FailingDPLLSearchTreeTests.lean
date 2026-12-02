/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.FailingDPLLSearchTree
import CSLibExt.Logics.Propositional.CNF.ResolutionTreeSize

/-!
# Regression tests for failing DPLL search trees

## References

The two-variable example uses the four-clause formula and resolution order of
`CNF.exTwoVar` and `CNF.exTwoVarDerivation` in `CSLibExt.Logics.Propositional.CNF.ResolutionSize`,
but tests the separate `CNF.ResolutionTree` API, which also supports weakening.
-/

namespace Cslib.Algorithms.SAT.DPLL

open Cslib.Logic.LegacyPL

private def emptyConflict : FailingDPLLTree [[]] (fun _ ↦ none) 1 :=
  .conflict [] (by simp) (by simp)

-- The zero-variable refutation is the input leaf itself.
example : ∃ r : CNF.ResolutionTree [[]] [], r.proofSize = 1 :=
  ⟨.ax (by simp), CNF.ResolutionTree.proofSize_ax _⟩

example : ∃ r : CNF.ResolutionTree [[]] [], r.proofSize ≤ 1 := by
  have hv : (CNF.vars [[]]) = ∅ := by
    ext x
    simp
  simpa [hv] using exists_bounded_resolution_refutation emptyConflict

private abbrev units : CNF := [[(0, true)], [(0, false)]]

private def unitConflict : FailingDPLLTree units (fun _ ↦ none) 1 :=
  .unit 0 true rfl [(0, true)] (by simp) (by simp) (by simp)
    (.conflict [(0, false)] (by simp) (by simp))

-- The propagated branch conflicts with the negative unit; the omitted branch conflicts with
-- the positive unit. Two axiom lines and one inference give exactly three nodes.
example : ∃ C, ∃ r : units.ResolutionTree C, C = [] ∧ r.proofSize = 3 := by
  let r := CNF.ResolutionTree.resolve 0
    (CNF.ResolutionTree.ax (C := [(0, true)]) (φ := units) (by simp))
    (CNF.ResolutionTree.ax (C := [(0, false)]) (by simp)) (by simp) (by simp)
  refine ⟨_, r, List.eq_nil_iff_forall_not_mem.mpr ?_, ?_⟩
  · intro l
    simp [CNFClause.mem_resolvent]
  · simp [r]

example : ∃ r : units.ResolutionTree [], r.proofSize ≤ 3 := by
  have hv : units.vars = {0} := by
    ext x
    simp
  simpa [hv] using exists_bounded_resolution_refutation unitConflict

private abbrev unitChain : CNF := [[(0, true)], [(0, false), (1, false)], [(1, true)]]

-- The second reason is not an input unit: the first step makes its other literal false.
-- The propagation polarities differ, and the two unary nodes still count as just one leaf.
private def chainConflict : FailingDPLLTree unitChain (fun _ ↦ none) 1 := by
  refine .unit 0 true rfl [(0, true)] (by simp) (by simp) (by simp) ?_
  refine .unit 1 false (by simp) [(0, false), (1, false)]
    (by simp) (by simp) ?_ ?_
  · intro l hl hne
    have heq : l = (0, false) := (List.mem_cons.mp hl).resolve_right
      (fun h ↦ hne (List.mem_singleton.mp h))
    subst l
    simp
  · exact .conflict [(1, true)] (by simp) (by simp)

-- Resolve the last conflict with its reason on 1, then use the first reason on 0.
example : ∃ C, ∃ r : unitChain.ResolutionTree C, C = [] ∧ r.proofSize = 5 := by
  let r₁ := CNF.ResolutionTree.resolve 1
    (CNF.ResolutionTree.ax (C := [(1, true)]) (φ := unitChain) (by simp))
    (CNF.ResolutionTree.ax (C := [(0, false), (1, false)]) (by simp)) (by simp) (by simp)
  let r := CNF.ResolutionTree.resolve 0
    (CNF.ResolutionTree.ax (C := [(0, true)]) (by simp)) r₁ (by simp) (by simp)
  refine ⟨_, r, List.eq_nil_iff_forall_not_mem.mpr ?_, ?_⟩
  · intro l hl
    simp [CNFClause.mem_resolvent] at hl
    tauto
  · simp [r, r₁]

example : ∃ r : unitChain.ResolutionTree [], r.proofSize ≤ 5 := by
  have hv : unitChain.vars = {0, 1} := by
    ext x
    simp
  simpa [hv] using exists_bounded_resolution_refutation chainConflict

private abbrev square : CNF :=
  [[(0, true), (1, true)], [(0, true), (1, false)],
    [(0, false), (1, true)], [(0, false), (1, false)]]

-- The four assignments to variables 0 and 1 falsify four different input clauses.
private def squareConflict : FailingDPLLTree square (fun _ ↦ none) 4 := by
  refine .branch (s₀ := 2) (s₁ := 2) 0 rfl ?_ ?_
  · refine .branch (s₀ := 1) (s₁ := 1) 1 (by simp) ?_ ?_
    · exact .conflict [(0, true), (1, true)] (by simp) (by simp)
    · exact .conflict [(0, true), (1, false)] (by simp) (by simp)
  · refine .branch (s₀ := 1) (s₁ := 1) 1 (by simp) ?_ ?_
    · exact .conflict [(0, false), (1, true)] (by simp) (by simp)
    · exact .conflict [(0, false), (1, false)] (by simp) (by simp)

-- Independently resolve the two pairs on 1 and then resolve on 0. Both intermediate clauses
-- contain two copies of their remaining literal; the final inference removes both copies.
example : ∃ C, ∃ r : square.ResolutionTree C, C = [] ∧ r.proofSize = 7 := by
  let r₀ := CNF.ResolutionTree.resolve 1
    (CNF.ResolutionTree.ax (C := [(0, true), (1, true)]) (φ := square) (by simp))
    (CNF.ResolutionTree.ax (C := [(0, true), (1, false)]) (by simp)) (by simp) (by simp)
  let r₁ := CNF.ResolutionTree.resolve 1
    (CNF.ResolutionTree.ax (C := [(0, false), (1, true)]) (φ := square) (by simp))
    (CNF.ResolutionTree.ax (C := [(0, false), (1, false)]) (by simp)) (by simp) (by simp)
  let r := CNF.ResolutionTree.resolve 0 r₀ r₁
    (by simp [CNFClause.mem_resolvent]) (by simp [CNFClause.mem_resolvent])
  refine ⟨_, r, List.eq_nil_iff_forall_not_mem.mpr ?_, ?_⟩
  · intro l hl
    rcases CNFClause.mem_resolvent.mp hl with ⟨hm, hne⟩ | ⟨hm, hne⟩
    · simp [CNFClause.mem_resolvent] at hm
      exact hne (by tauto)
    · simp [CNFClause.mem_resolvent] at hm
      exact hne (by tauto)
  · simp [r, r₀, r₁]

example : ∃ r : square.ResolutionTree [], r.proofSize ≤ 23 := by
  have hv : square.vars = {0, 1} := by
    ext x
    simp
    tauto
  simpa [hv] using exists_bounded_resolution_refutation squareConflict

end Cslib.Algorithms.SAT.DPLL
