/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.NetworkMoves
import Mathlib.Tactic.FinCases

/-! # Interchanging the middle vertices of a path on four vertices -/

@[expose] public section

namespace SimpleGraph.NetworkMovesTest

private def path (a b : Fin 4) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => (x = 0 ∧ y = a) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = 3)

private theorem swapMiddle : (path 1 2).IsNNI (path 2 1) := by
  refine ⟨0, 1, 2, 3, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [path, fromRel_adj]; decide)
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Set.mem_sdiff, mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff, path,
      fromRel_adj]
    fin_cases x <;> fin_cases y <;> decide

example : (path 2 1).IsNNI (path 1 2) := swapMiddle.symm

-- A complete graph has no two missing chords on which an NNI can operate.
example : ¬ (⊤ : SimpleGraph (Fin 4)).IsNNI (path 1 2) := by
  rintro ⟨a, b, c, d, _, _, _, _, hac, _, h, _⟩
  exact hac h.ne

end SimpleGraph.NetworkMovesTest
