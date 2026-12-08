/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open StatMech.OSSS

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumSufficientReasonDecisionTreesInstance) :
    minimumSufficientReasonDecisionTreesDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumSufficientReasonDecisionTreesFeasible i := by
  simp [minimumSufficientReasonDecisionTreesDec, bitDecode_bitEncode]

/-- The tree that queries feature `0` and answers it: true on true, false on false. -/
private abbrev query : List (Bool × ℕ) := [(true, 0), (false, 1), (false, 0)]

/-- The tree of an instance with the query tokens and `x = (true)`. -/
private theorem tree_query (k : ℕ) :
    tree ((query, [true], k) : MinimumSufficientReasonDecisionTreesInstance) =
      .node ⟨0, Nat.zero_lt_one⟩ (.leaf true) (.leaf false) := rfl

/-- `parse` reads the query tree and leaves no tokens. -/
example : parse 1 3 query = some (.node 0 (.leaf true) (.leaf false), []) := rfl

/-- A leaf token `(false, 2)` is not a leaf, so `parse` fails. -/
example : parse 1 1 [(false, 2)] = none := rfl

/-- A node naming feature `1` over one feature fails. -/
example : parse 1 3 [(true, 1), (false, 0), (false, 0)] = none := rfl

/-- One unit of fuel cannot read a node and its two leaves. -/
example : parse 1 1 query = none := rfl

/-- A leaf followed by an extra token parses, returning the extra token. -/
example : parse 0 2 [(false, 0), (false, 1)] = some (.leaf false, [(false, 1)]) := rfl

/-- That leftover token makes the instance malformed, although the bound `0` suffices for the
constant tree that `tree` reads from it. -/
example :
    MinimumSufficientReasonDecisionTreesFeasible
        (([(false, 0), (false, 1)], [], 0) : MinimumSufficientReasonDecisionTreesInstance) ∧
      minimumSufficientReasonDecisionTreesDec (bitEncode
        (([(false, 0), (false, 1)], [], 0) : MinimumSufficientReasonDecisionTreesInstance)) =
          false := by
  have hw : ¬ WellFormed
      (([(false, 0), (false, 1)], [], 0) : MinimumSufficientReasonDecisionTreesInstance) :=
    fun h => absurd h.1 (by decide)
  exact ⟨⟨∅, le_rfl, fun _ _ => rfl⟩,
    by simp [minimumSufficientReasonDecisionTreesDec, bitDecode_bitEncode, hw]⟩

/-- The query tree on `x = (true)` needs feature `0`: the bound `1` is met. -/
example :
    minimumSufficientReasonDecisionTreesDec
        (bitEncode ((query, [true], 1) : MinimumSufficientReasonDecisionTreesInstance)) =
          true := by
  refine (dec_bitEncode _).2 ⟨⟨rfl, ?_⟩, {⟨0, by decide⟩}, le_rfl, fun x' hx' => ?_⟩
  · rw [tree_query]
    simp [IsFree, features]
  · have h0 := hx' ⟨0, by decide⟩ (Finset.mem_singleton_self _)
    simp only [List.get] at h0
    rw [tree_query]
    simp only [DecisionTree.eval, List.get]
    rw [h0]
    rfl

/-- With the bound `0` the empty set must suffice, but changing feature `0` changes the answer. -/
example :
    WellFormed ((query, [true], 0) : MinimumSufficientReasonDecisionTreesInstance) ∧
      minimumSufficientReasonDecisionTreesDec
        (bitEncode ((query, [true], 0) : MinimumSufficientReasonDecisionTreesInstance)) =
          false := by
  have hw : WellFormed ((query, [true], 0) : MinimumSufficientReasonDecisionTreesInstance) :=
    ⟨rfl, by rw [tree_query]; simp [IsFree, features]⟩
  have hf : ¬ MinimumSufficientReasonDecisionTreesFeasible
      ((query, [true], 0) : MinimumSufficientReasonDecisionTreesInstance) := by
    rintro ⟨S, hS, h⟩
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    have := h (fun _ => false) (by simp)
    rw [tree_query] at this
    simp [DecisionTree.eval] at this
  exact ⟨hw, by simp [minimumSufficientReasonDecisionTreesDec, bitDecode_bitEncode, hw, hf]⟩

/-- A tree querying feature `0` twice on one path is not free, so the instance is malformed. -/
example :
    ¬ WellFormed (([(true, 0), (true, 0), (false, 0), (false, 1), (false, 0)], [true], 1) :
      MinimumSufficientReasonDecisionTreesInstance) := by
  rintro ⟨-, h⟩
  have ht : tree (([(true, 0), (true, 0), (false, 0), (false, 1), (false, 0)], [true], 1) :
      MinimumSufficientReasonDecisionTreesInstance) =
        .node ⟨0, Nat.zero_lt_one⟩ (.node ⟨0, Nat.zero_lt_one⟩ (.leaf false) (.leaf true))
          (.leaf false) := rfl
  rw [ht] at h
  simp [IsFree, features] at h

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumSufficientReasonDecisionTreesDec [true] = false := by
  have h : bitDecode (α := MinimumSufficientReasonDecisionTreesInstance) [true] = none := rfl
  simp [minimumSufficientReasonDecisionTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees
