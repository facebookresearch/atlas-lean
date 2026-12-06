/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BipartiteCrossingNumberDefs
import Mathlib.Data.List.Permutation

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open OneSidedCrossingMinimization (crossings)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BipartiteCrossingNumberInstance) :
    bipartiteCrossingNumberDec (bitEncode i) = true ↔
      WellFormed i ∧ BipartiteCrossingNumberFeasible i := by
  simp [bipartiteCrossingNumberDec, bitDecode_bitEncode]

/-- `V₁ = [0, 1]`, `V₂ = [2, 3]` and the complete bipartite edge set between them; bound `K`. -/
private abbrev k22 (K : ℕ) : BipartiteCrossingNumberInstance :=
  ([0, 1], [2, 3], [(0, 2), (0, 3), (1, 2), (1, 3)], K)

/-- Two parallel edges `0 - 2` and `1 - 3` drawn in the given orders do not cross. -/
example : bipartiteCrossingNumberDec
    (bitEncode (([0, 1], [2, 3], [(0, 2), (1, 3)], 0) : BipartiteCrossingNumberInstance)) =
      true := by
  have hw : WellFormed
      (([0, 1], [2, 3], [(0, 2), (1, 3)], 0) : BipartiteCrossingNumberInstance) := by
    unfold WellFormed; decide
  have hf : BipartiteCrossingNumberFeasible
      (([0, 1], [2, 3], [(0, 2), (1, 3)], 0) : BipartiteCrossingNumberInstance) :=
    ⟨[0, 1], [2, 3], List.Perm.refl _, List.Perm.refl _, by decide⟩
  simp [bipartiteCrossingNumberDec, bitDecode_bitEncode, hw, hf]

/-- Every drawing of `K_{2,2}` has a crossing: in all four pairs of orders, `crossings` is `1`. -/
private theorem k22_infeasible : ¬ BipartiteCrossingNumberFeasible (k22 0) := by
  rintro ⟨o₁, o₂, h₁, h₂, hK⟩
  have key : ∀ o₁ ∈ ([0, 1] : List ℕ).permutations', ∀ o₂ ∈ ([2, 3] : List ℕ).permutations',
      ¬ crossings o₁ o₂ [(0, 2), (0, 3), (1, 2), (1, 3)] ≤ 0 := by
    decide
  exact key o₁ (List.mem_permutations'.2 h₁) o₂ (List.mem_permutations'.2 h₂) hK

/-- The decision problem rejects `K_{2,2}` with bound `0`, a well-formed instance. -/
example : WellFormed (k22 0) ∧ bipartiteCrossingNumberDec (bitEncode (k22 0)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [bipartiteCrossingNumberDec, bitDecode_bitEncode, k22_infeasible]⟩

/-- `crossings` counts ordered pairs of edges whose ends are in opposite orders: in `K_{2,2}`
drawn in the given orders only `0 - 3` and `1 - 2` cross. -/
example : crossings [0, 1] [2, 3] [(0, 2), (0, 3), (1, 2), (1, 3)] = 1 := by decide

/-- Repeated edges are allowed and each copy counts: two copies of `0 - 3` with one `1 - 2`
cross twice. -/
example : WellFormed (([0, 1], [2, 3], [(0, 3), (0, 3), (1, 2)], 2) :
      BipartiteCrossingNumberInstance) ∧
    crossings [0, 1] [2, 3] [(0, 3), (0, 3), (1, 2)] = 2 :=
  ⟨by unfold WellFormed; decide, by decide⟩

/-- Malformed: `V₁` lists `0` twice. A drawing without crossings exists, so the feasibility
predicate alone accepts the instance; `WellFormed` rejects it. -/
example : BipartiteCrossingNumberFeasible
      (([0, 0], [2], [(0, 2)], 0) : BipartiteCrossingNumberInstance) ∧
    bipartiteCrossingNumberDec
      (bitEncode (([0, 0], [2], [(0, 2)], 0) : BipartiteCrossingNumberInstance)) = false := by
  have hw : ¬ WellFormed (([0, 0], [2], [(0, 2)], 0) : BipartiteCrossingNumberInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[0, 0], [2], List.Perm.refl _, List.Perm.refl _, by decide⟩, by
    simp [bipartiteCrossingNumberDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge inside `V₂`, and an edge to a missing vertex. -/
example : ¬ WellFormed (([0], [2, 3], [(2, 3)], 0) : BipartiteCrossingNumberInstance) ∧
    ¬ WellFormed (([0], [2], [(0, 5)], 0) : BipartiteCrossingNumberInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bipartiteCrossingNumberDec [true] = false := by
  have h : bitDecode (α := BipartiteCrossingNumberInstance) [true] = none := rfl
  simp [bipartiteCrossingNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.BipartiteCrossingNumber
