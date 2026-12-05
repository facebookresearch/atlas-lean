/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.RamseyWitnessBounds
import Mathlib.Tactic.FinCases

/-! The two-vertex Ramsey calculation tests both directions of the witness API. -/

namespace MathlibExtTest.Combinatorics.SimpleGraph.RamseyWitnessBounds

open _root_.SimpleGraph

private theorem univ_clique_of_edge (G : SimpleGraph (Fin 2)) (h : G.Adj 0 1) :
    G.IsNClique 2 Finset.univ := by
  refine ⟨?_, by decide⟩
  intro x _hx y _hy hxy
  fin_cases x <;> fin_cases y
  · exact (hxy rfl).elim
  · exact h
  · exact h.symm
  · exact (hxy rfl).elim

private theorem forces_two_two : classicalRamsey 2 2 2 := by
  rw [classicalRamsey_iff_clique_or_independent]
  intro G
  classical
  by_cases h : G.Adj 0 1
  · exact Or.inl ⟨Finset.univ, univ_clique_of_edge G h⟩
  · have hc : Gᶜ.Adj 0 1 := by
      rw [compl_adj]
      exact ⟨by decide, h⟩
    refine Or.inr ⟨Finset.univ, ?_⟩
    rw [← isNClique_compl]
    exact univ_clique_of_edge Gᶜ hc

example : graphRamsey 2 2 = 2 := by
  have hex : ∃ N : ℕ, classicalRamsey 2 2 N := ⟨2, forces_two_two⟩
  have hlo : 1 < graphRamsey 2 2 := by
    apply (lt_graphRamsey_iff_exists_avoiding hex).2
    refine ⟨⊥, ?_, ?_⟩
    · intro A hA
      have hcard : A.card ≤ 1 := by simpa using Finset.card_le_univ A
      exact (by decide : ¬(2 ≤ (1 : ℕ))) (hA.2 ▸ hcard)
    · intro B hB
      have hcard : B.card ≤ 1 := by simpa using Finset.card_le_univ B
      exact (by decide : ¬(2 ≤ (1 : ℕ))) (hB.2 ▸ hcard)
  exact le_antisymm ((graphRamsey_le_iff_classicalRamsey hex).2 forces_two_two)
    (Nat.succ_le_of_lt hlo)

end MathlibExtTest.Combinatorics.SimpleGraph.RamseyWitnessBounds
