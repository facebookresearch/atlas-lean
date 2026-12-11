/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.KRFDistanceCayleyCLT
import Mathlib.Tactic.FinCases

/-! # Tests for local RF splits, including truncation on a four-vertex path -/

@[expose] public section

open SimpleGraph Phylogenetics.Cayley

example {n : ℕ} (T : Tree n) (k : ℕ) : rfDistance T T k = 0 := by
  classical
  simp [rfDistance]

private def pathFour : Tree 4 := ⟨_, isTree_pathGraph_add_one 3⟩

example : (localSplits pathFour 1).card = 3 ∧ (localSplits pathFour 2).card = 3 :=
  ⟨card_localSplits _ _, card_localSplits _ _⟩

example : localSplit pathFour 0 s(0, 1) = s(({0} : Set (Fin 4)), {1}) :=
  localSplit_zero _ _

private lemma within_one (H : SimpleGraph (Fin 4)) (u x : Fin 4) :
    (H.Reachable u x ∧ H.dist u x ≤ 1) ↔ x = u ∨ H.Adj u x := by
  constructor
  · rintro ⟨hr, hd⟩
    by_cases h : u = x
    · exact Or.inl h.symm
    · have := hr.pos_dist_of_ne h
      exact Or.inr (H.dist_eq_one_iff_adj.mp (by omega))
  · rintro (rfl | h)
    · exact ⟨Reachable.refl _, by simp⟩
    · exact ⟨h.reachable, (H.dist_eq_one_iff_adj.mpr h).le⟩

-- At radius n-3 an end split is not an ordinary bipartition: label 3 is missing.
example : localSplit pathFour 1 s(0, 1) = s(({0} : Set (Fin 4)), {1, 2}) := by
  let H := (pathGraph 4).deleteEdges {s(0, 1)}
  change s({x | H.Reachable 0 x ∧ H.dist 0 x ≤ 1}, {x | H.Reachable 1 x ∧ H.dist 1 x ≤ 1}) = _
  apply congrArg₂ Sym2.mk
  · ext x
    change (H.Reachable 0 x ∧ H.dist 0 x ≤ 1) ↔ _
    rw [within_one]
    fin_cases x <;> decide
  · ext x
    change (H.Reachable 1 x ∧ H.dist 1 x ≤ 1) ↔ _
    rw [within_one]
    fin_cases x <;> decide
