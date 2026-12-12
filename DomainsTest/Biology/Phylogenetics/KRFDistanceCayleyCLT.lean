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

-- At radius n-3 an end split is not an ordinary bipartition: label 3 is missing.
example : localSplit pathFour 1 s(0, 1) = s(({0} : Set (Fin 4)), {1, 2}) := by
  let H := (pathGraph 4).deleteEdges {s(0, 1)}
  change s(H.ball 0 2, H.ball 1 2) = _
  simp only [SimpleGraph.ball_two]
  apply congrArg₂ Sym2.mk <;> ext x <;> fin_cases x <;> decide

-- Above the number of labels, both factors responsible for the moment identity vanish.
example {n k : ℕ} (hk : n < k) (T T' : Tree n) :
    (sharedSingletonSplits T T' (n - 2)).descFactorial k = 0 ∧ n.choose k = 0 := by
  classical
  refine ⟨Nat.descFactorial_eq_zero_iff_lt.mpr ?_, Nat.choose_eq_zero_of_lt hk⟩
  let A := localSplits T (n - 2)
  let B := localSplits T' (n - 2)
  have h₁ : sharedSingletonSplits T T' (n - 2) ≤ (A ∩ B).card := Finset.card_filter_le _ _
  have h₂ : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have h₃ : A.card = n - 1 := card_localSplits _ _
  omega
