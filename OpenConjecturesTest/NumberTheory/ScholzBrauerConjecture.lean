/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ScholzBrauerConjecture.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ScholzBrauerConjecture

example : IsAdditionChain [1] := by unfold IsAdditionChain; decide
example : IsAdditionChain [1, 2] := by unfold IsAdditionChain; decide
example : IsAdditionChain [1, 2, 3, 6, 12, 24, 30, 31] := by
  unfold IsAdditionChain
  decide
example : ¬ IsAdditionChain [] := by unfold IsAdditionChain; decide
example : ¬ IsAdditionChain [1, 3] := by unfold IsAdditionChain; decide
example : ¬ IsAdditionChain [1, 2, 2] := by unfold IsAdditionChain; decide
example : ¬ IsAdditionChain [1, 2, 4, 3] := by unfold IsAdditionChain; decide

-- A source-valid chain exists for every positive input, so the minimum cannot be empty-set junk.
theorem positive_input_has_addition_chain (n : ℕ) (hn : 0 < n) :
    ∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some n ∧ c.length = (n - 1) + 1 := by
  refine ⟨List.range' 1 n, ⟨?_, List.pairwise_lt_range', ?_⟩, ?_, ?_⟩
  · simp [List.head?_range', Nat.ne_of_gt hn]
  · intro x hx hx1
    have hxrange := List.mem_range'_1.mp hx
    refine ⟨1, List.mem_range'_1.mpr (by omega), x - 1,
      List.mem_range'_1.mpr (by omega), by omega⟩
  · simp [List.getLast?_range', Nat.ne_of_gt hn]
  · simp only [List.length_range']
    omega

example : additionChainLength 1 = 0 := by
  apply Nat.le_zero.mp
  exact Nat.sInf_le ⟨[1], by unfold IsAdditionChain; decide, rfl, rfl⟩

example (h : scholz_brauer_addition_chain_bound) :
    additionChainLength 31 ≤ 4 + additionChainLength 5 := h 5 (by decide)

-- A shorter chain bounds the minimum even when a longer chain also exists.
example : IsAdditionChain [1, 2, 3, 4] := by unfold IsAdditionChain; decide
example : additionChainLength 4 ≤ 2 :=
  Nat.sInf_le ⟨[1, 2, 4], by unfold IsAdditionChain; decide, rfl, rfl⟩
