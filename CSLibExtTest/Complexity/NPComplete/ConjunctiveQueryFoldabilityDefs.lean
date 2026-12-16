/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConjunctiveQueryFoldabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ConjunctiveQueryFoldabilityInstance) :
    conjunctiveQueryFoldabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ ConjunctiveQueryFoldabilityFeasible i := by
  simp [conjunctiveQueryFoldabilityDec, bitDecode_bitEncode]

/-- The distinguished variable `x` is the term `(1, 0)` and the undistinguished `y` is `(2, 0)`.
-/
private abbrev x : ℕ × ℕ := (1, 0)

/-- The undistinguished variable `y`. -/
private abbrev y : ℕ × ℕ := (2, 0)

/-- `subst` replaces undistinguished variables only. -/
example : subst (fun _ => (0, 3)) y = (0, 3) ∧ subst (fun _ => (0, 3)) x = x := ⟨rfl, rfl⟩

/-- Terms are a constant `(0, d)`, a distinguished `(1, k)` or an undistinguished `(2, k)`
variable, each below its count. -/
example : IsTerm 1 1 1 (0, 0) ∧ IsTerm 1 1 1 x ∧ IsTerm 1 1 1 y ∧ ¬ IsTerm 1 1 1 (3, 0) ∧
    ¬ IsTerm 1 1 1 (1, 1) := by
  unfold IsTerm; decide

/-- `Q(x) ← R(x, y), R(x, x)` folds onto `Q(x) ← R(x, x)` with `y ↦ x`. -/
private abbrev foldable : ConjunctiveQueryFoldabilityInstance :=
  (0, [(2, [])], 1, 1, ([0], [(0, [x, y]), (0, [x, x])]), ([0], [(0, [x, x])]))

/-- The decision problem accepts the foldable query. -/
example : conjunctiveQueryFoldabilityDec (bitEncode foldable) = true :=
  (dec_bitEncode _).2 ⟨by
    unfold WellFormed IsQuery IsTerm; refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide,
    fun _ => x, by unfold IsTerm; decide, rfl, by decide⟩

/-- A query with one atom cannot fold onto two different atoms. -/
private abbrev unfoldable : ConjunctiveQueryFoldabilityInstance :=
  (0, [(2, [])], 1, 1, ([0], [(0, [x, y])]), ([0], [(0, [x, x]), (0, [x, y])]))

/-- The image of one atom is one atom, so it cannot equal both atoms of the target. -/
private theorem unfoldable_infeasible : ¬ ConjunctiveQueryFoldabilityFeasible unfoldable := by
  rintro ⟨σ, -, -, h⟩
  have m1 : ((0, [x, x]) : ℕ × List (ℕ × ℕ)) ∈ ([(0, [x, x]), (0, [x, y])] :
      List (ℕ × List (ℕ × ℕ))).toFinset := by decide
  have m2 : ((0, [x, y]) : ℕ × List (ℕ × ℕ)) ∈ ([(0, [x, x]), (0, [x, y])] :
      List (ℕ × List (ℕ × ℕ))).toFinset := by decide
  change _ = ([(0, [x, x]), (0, [x, y])] : List (ℕ × List (ℕ × ℕ))).toFinset at h
  rw [← h] at m1 m2
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq, Finset.mem_singleton] at m1 m2
  rw [← m2] at m1
  exact absurd m1 (by decide)

/-- The decision problem rejects the well-formed unfoldable pair. -/
example : WellFormed unfoldable ∧ conjunctiveQueryFoldabilityDec (bitEncode unfoldable) = false :=
  ⟨by unfold WellFormed IsQuery IsTerm; refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide,
    by simp [conjunctiveQueryFoldabilityDec, bitDecode_bitEncode, unfoldable_infeasible]⟩

/-- The heads must agree: folding cannot change the distinguished variables. -/
example : ¬ ConjunctiveQueryFoldabilityFeasible
    (0, [(2, [])], 2, 0, ([0], [(0, [x, x])]), ([1], [(0, [x, x])])) := by
  rintro ⟨-, -, h, -⟩
  exact absurd h (by decide)

/-- A query over the missing relation `5` folds onto itself, but it is malformed. -/
example : ConjunctiveQueryFoldabilityFeasible
      (0, [(2, [])], 1, 0, ([0], [(5, [x])]), ([0], [(5, [x])])) ∧
    ¬ WellFormed ((0, [(2, [])], 1, 0, ([0], [(5, [x])]), ([0], [(5, [x])])) :
      ConjunctiveQueryFoldabilityInstance) :=
  ⟨⟨fun _ => x, fun k hk => absurd hk (Nat.not_lt_zero _), rfl, rfl⟩,
    fun h => absurd (h.2.1.2 _ (List.mem_singleton_self _)).1 (by decide)⟩

/-- Malformed: a database tuple naming a constant beyond the domain. -/
example : ¬ WellFormed ((1, [(1, [[3]])], 0, 0, ([], []), ([], [])) :
    ConjunctiveQueryFoldabilityInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : conjunctiveQueryFoldabilityDec [true] = false := by
  have h : bitDecode (α := ConjunctiveQueryFoldabilityInstance) [true] = none := rfl
  simp [conjunctiveQueryFoldabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability
