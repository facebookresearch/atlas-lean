/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import MathlibExt.Combinatorics.SimpleGraph.PerfectEliminationColoring

/-!
# Tests for `MathlibExt.Combinatorics.SimpleGraph.PerfectEliminationColoring`

* Along the order `0, 1, 2` of the path on three vertices, a perfect elimination order, the
  chromatic number equals the clique number.
* For the triangle along `0, 1, 2`, the greedy coloring uses exactly the colors `0, 1, 2`, and the
  chromatic number is `3`.
-/

namespace SimpleGraph

-- The clique number of the triangle is `3`.
private theorem cliqueNum_cycleGraph_three : (cycleGraph 3).cliqueNum = 3 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph 3).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    simpa using Finset.card_le_univ s
  · have h : (cycleGraph 3).IsClique ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
      intro x _ y _ hxy
      fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
    simpa using h.card_le_cliqueNum

-- The path along `0, 1, 2`: chromatic number equals clique number.
example : (pathGraph 3).chromaticNumber = (pathGraph 3).cliqueNum :=
  ((pathGraph 3).greedy_coloring_perfectEliminationOrder (Equiv.refl _)
    (isPerfectEliminationOrder_iff.mpr (by decide))).2.2

-- The triangle along `0, 1, 2`: the greedy coloring uses exactly the colors `0, 1, 2`.
example : ∃ c : Fin 3 → ℕ, (∀ i : Fin 3, c i = sInf {k | ∀ j, i < j →
      (cycleGraph 3).Adj i j → c j ≠ k}) ∧ Set.range c = Set.Iio 3 := by
  have h := (cycleGraph 3).greedy_coloring_perfectEliminationOrder (Equiv.refl _)
    (isPerfectEliminationOrder_iff.mpr (by decide))
  obtain ⟨c, hc, -⟩ := h.1
  refine ⟨c, hc, ?_⟩
  rw [(h.2.1 c hc).2, cliqueNum_cycleGraph_three]

-- The triangle needs three colors.
example : (cycleGraph 3).chromaticNumber = 3 := by
  rw [((cycleGraph 3).greedy_coloring_perfectEliminationOrder (Equiv.refl _)
    (isPerfectEliminationOrder_iff.mpr (by decide))).2.2, cliqueNum_cycleGraph_three]
  rfl

end SimpleGraph
