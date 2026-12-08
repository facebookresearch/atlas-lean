/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RelationInstanceKeyDefs

namespace MetaMathlibExt.Complexity.NPComplete.RelationInstanceKey

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RelationInstanceKeyInstance) :
    relationInstanceKeyDec (bitEncode i) = true ↔ WellFormed i ∧ RelationInstanceKeyFeasible i := by
  simp [relationInstanceKeyDec, bitDecode_bitEncode]

/-- `tuple` reads a short tuple's missing entries as `0`. -/
example : tuple ((2, [], 1) : RelationInstanceKeyInstance) [5] ⟨1, by decide⟩ = 0 := rfl

/-- The tuples `00` and `01` differ in column `1`, so `{1}` is a key of size `1`. -/
example : relationInstanceKeyDec (bitEncode ((2, [[0, 0], [0, 1]], 1) :
    RelationInstanceKeyInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {1}, by decide, ?_⟩
  rintro t ⟨t₀, ht₀, rfl⟩ u ⟨u₀, hu₀, rfl⟩ hagree
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₀ hu₀
  rcases ht₀ with rfl | rfl <;> rcases hu₀ with rfl | rfl <;> revert hagree <;> decide

/-- The tuples `00`, `01` and `10` agree pairwise on one column, so no single column is a key.
-/
private theorem three_infeasible :
    ¬ RelationInstanceKeyFeasible ((2, [[0, 0], [0, 1], [1, 0]], 1) :
      RelationInstanceKeyInstance) := by
  rintro ⟨X, hX, h⟩
  have key : ∀ X : Finset (Fin 2), X.card ≤ 1 →
      (∀ a ∈ X, tuple ((2, [[0, 0], [0, 1], [1, 0]], 1) : RelationInstanceKeyInstance) [0, 0] a =
        tuple ((2, [[0, 0], [0, 1], [1, 0]], 1) : RelationInstanceKeyInstance) [0, 1] a) ∨
      (∀ a ∈ X, tuple ((2, [[0, 0], [0, 1], [1, 0]], 1) : RelationInstanceKeyInstance) [0, 0] a =
        tuple ((2, [[0, 0], [0, 1], [1, 0]], 1) : RelationInstanceKeyInstance) [1, 0] a) := by
    decide
  rcases key X hX with hk | hk
  · have := h _ ⟨[0, 0], by simp, rfl⟩ _ ⟨[0, 1], by simp, rfl⟩ hk ⟨1, by decide⟩ (by simp)
    exact absurd this (by decide)
  · have := h _ ⟨[0, 0], by simp, rfl⟩ _ ⟨[1, 0], by simp, rfl⟩ hk ⟨0, by decide⟩ (by simp)
    exact absurd this (by decide)

/-- The decision problem rejects the well-formed three tuples with bound `1`. -/
example : WellFormed ((2, [[0, 0], [0, 1], [1, 0]], 1) : RelationInstanceKeyInstance) ∧
    relationInstanceKeyDec (bitEncode ((2, [[0, 0], [0, 1], [1, 0]], 1) :
      RelationInstanceKeyInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [relationInstanceKeyDec, bitDecode_bitEncode, three_infeasible]⟩

/-- A relation of arity two cannot contain a one-column tuple. -/
example :
    relationInstanceKeyDec (bitEncode ((2, [[0]], 1) : RelationInstanceKeyInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[0]], 1) : RelationInstanceKeyInstance) := by
    unfold WellFormed; decide
  simp [relationInstanceKeyDec, bitDecode_bitEncode, hw]

/-- That one-column tuple reads as `00`, and a single tuple makes the empty set a key: the
instance is feasible, and only well-formedness rejects it. -/
example : RelationInstanceKeyFeasible ((2, [[0]], 1) : RelationInstanceKeyInstance) := by
  refine ⟨∅, by decide, ?_⟩
  rintro t ⟨t₀, ht₀, rfl⟩ u ⟨u₀, hu₀, rfl⟩ -
  simp only [List.mem_singleton] at ht₀ hu₀
  subst ht₀ hu₀
  exact fun _ _ => rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : relationInstanceKeyDec [true] = false := by
  have h : bitDecode (α := RelationInstanceKeyInstance) [true] = none := rfl
  simp [relationInstanceKeyDec, h]

end MetaMathlibExt.Complexity.NPComplete.RelationInstanceKey
