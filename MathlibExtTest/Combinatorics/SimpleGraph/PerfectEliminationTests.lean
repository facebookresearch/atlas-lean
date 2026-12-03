/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination

namespace SimpleGraph

-- Along 0, 1, 2 the path has at most one later neighbor at each position.
example : (pathGraph 3).IsChordal := by
  refine isChordal_iff_exists_perfectEliminationOrder.mpr ⟨3, Equiv.refl _, ?_⟩
  apply isPerfectEliminationOrder_iff.mpr
  decide

-- A triangle is allowed: the first vertex has two later neighbors, and they are adjacent.
example : (cycleGraph 3).IsPerfectEliminationOrder (Equiv.refl _) := by
  apply isPerfectEliminationOrder_iff.mpr
  decide

-- Starting at the middle vertex (1, 0, 2) leaves both nonadjacent endpoints later.
example : ¬ (pathGraph 3).IsPerfectEliminationOrder (Equiv.swap 0 1) := by
  intro h
  exact (show ¬ (pathGraph 3).Adj 0 2 by decide) <|
    isPerfectEliminationOrder_iff.mp h (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)

-- In the order 0, 2, 1, 3 of the four-vertex path, the first vertex is simplicial,
-- but at the second step vertex 2 has nonadjacent later neighbors 1 and 3.
example : ¬ (pathGraph 4).IsPerfectEliminationOrder (Equiv.swap 1 2) := by
  intro h
  exact (show ¬ (pathGraph 4).Adj 1 3 by decide) <|
    isPerfectEliminationOrder_iff.mp h (i := 1) (j := 2) (k := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)

-- No vertex of the four-cycle is simplicial: its two cycle neighbors are not adjacent.
private theorem cycle_four_not_clique_neighbors (v : Fin 4) :
    ¬ (cycleGraph 4).IsClique ((cycleGraph 4).neighborSet v) := by
  intro h
  have h₁ : (cycleGraph 4).Adj v (v - 1) := by fin_cases v <;> decide
  have h₂ : (cycleGraph 4).Adj v (v + 1) := by fin_cases v <;> decide
  have hne : v - 1 ≠ v + 1 := by fin_cases v <;> decide
  have hnot : ¬ (cycleGraph 4).Adj (v - 1) (v + 1) := by fin_cases v <;> decide
  exact hnot (h h₁ h₂ hne)

-- Every listing of the four-cycle fails at its first vertex.
example : ¬ (cycleGraph 4).IsChordal := by
  intro h
  obtain ⟨m, e, he⟩ := isChordal_iff_exists_perfectEliminationOrder.mp h
  have hm : m = 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  apply cycle_four_not_clique_neighbors (e 0)
  intro u hu v hv huv
  have huAdj : (cycleGraph 4).Adj (e 0) u := hu
  have hvAdj : (cycleGraph 4).Adj (e 0) v := hv
  have huLater : 0 < e.symm u :=
    lt_of_le_of_ne (Fin.zero_le _) fun heq => huAdj.ne (by simpa using congrArg e heq)
  have hvLater : 0 < e.symm v :=
    lt_of_le_of_ne (Fin.zero_le _) fun heq => hvAdj.ne (by simpa using congrArg e heq)
  have hne : e.symm u ≠ e.symm v := fun heq => huv (e.symm.injective heq)
  have hadj := isPerfectEliminationOrder_iff.mp he huLater hvLater hne
    (by simpa using huAdj) (by simpa using hvAdj)
  simpa using hadj

-- The empty graph is chordal: there are no positions to check in the empty listing.
example : (⊥ : SimpleGraph (Fin 0)).IsChordal := by
  refine isChordal_iff_exists_perfectEliminationOrder.mpr
    ⟨0, Equiv.refl _, isPerfectEliminationOrder_iff.mpr ?_⟩
  intro i
  exact i.elim0

end SimpleGraph
