/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.QuadraticKnapsackDefs

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : QuadraticKnapsackInstance) :
    quadraticKnapsackDec (bitEncode i) = true ↔ WellFormed i ∧ QuadraticKnapsackFeasible i := by
  simp [quadraticKnapsackDec, bitDecode_bitEncode]

/-- Two items of weight `1`, capacity `c`, a pair profit `q₀₁ = q₁₀ = 3` and no single-item
profit, and bound `K`. -/
private abbrev pair (c K : ℕ) : QuadraticKnapsackInstance := ([1, 1], c, [[0, 3], [3, 0]], K)

/-- The pair is well formed for any positive capacity. -/
private theorem pair_wellFormed (c K : ℕ) (hc : 0 < c) : WellFormed (pair c K) :=
  ⟨by dsimp only; decide, hc, rfl, by dsimp only; decide⟩

/-- Taking both items earns `q₀₁ + q₁₀ = 6` within capacity `2`: accepted with `K = 6`. -/
example : quadraticKnapsackDec (bitEncode (pair 2 6)) = true := by
  have hf : QuadraticKnapsackFeasible (pair 2 6) :=
    ⟨{0, 1}, by decide, by decide, by decide⟩
  simp [quadraticKnapsackDec, bitDecode_bitEncode, pair_wellFormed 2 6 (by decide), hf]

/-- With capacity `1` at most one item fits, and a single item earns `0`. -/
private theorem pair_one_infeasible : ¬ QuadraticKnapsackFeasible (pair 1 1) := by
  rintro ⟨S, hS, hw, hp⟩
  have hsub : S ⊆ Finset.range 2 := fun k hk => Finset.mem_range.2 (hS k hk)
  have key : ∀ T ⊆ Finset.range 2, ∑ k ∈ T, [1, 1].getD k 0 ≤ 1 →
      ∑ k ∈ T, ∑ l ∈ T, ([[0, 3], [3, 0]].getD k []).getD l 0 < 1 := by decide
  exact absurd hp (Nat.not_le.2 (key S hsub hw))

/-- The decision problem rejects the well-formed pair with capacity `1` and `K = 1`. -/
example : WellFormed (pair 1 1) ∧ quadraticKnapsackDec (bitEncode (pair 1 1)) = false :=
  ⟨pair_wellFormed 1 1 (by decide),
    by simp [quadraticKnapsackDec, bitDecode_bitEncode, pair_one_infeasible]⟩

/-- A missing profit entry reads as `0`: `(Q.getD 0 []).getD 5 0 = 0`. -/
example : (([[0, 3], [3, 0]] : List (List ℕ)).getD 0 []).getD 5 0 = 0 := rfl

/-- A zero weight is malformed, although the item then fits any capacity. -/
example : QuadraticKnapsackFeasible ([0], 1, [[2]], 2) ∧
    ¬ WellFormed (([0], 1, [[2]], 2) : QuadraticKnapsackInstance) :=
  ⟨⟨{0}, by decide, by decide, by decide⟩, fun h => absurd (h.1 0 (by simp)) (by decide)⟩

/-- A profit row of the wrong length is malformed, although the missing entry reads as `0`. -/
example : QuadraticKnapsackFeasible ([1, 1], 2, [[0, 3], [3]], 3) ∧
    ¬ WellFormed (([1, 1], 2, [[0, 3], [3]], 3) : QuadraticKnapsackInstance) :=
  ⟨⟨{0, 1}, by decide, by decide, by decide⟩,
    fun h => absurd (h.2.2.2 [3] (by simp)) (by decide)⟩

/-- A profit matrix with too few rows is malformed. -/
example : ¬ WellFormed (([1, 1], 2, [[0, 3]], 3) : QuadraticKnapsackInstance) := fun h =>
  absurd h.2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : quadraticKnapsackDec [true] = false := by
  have h : bitDecode (α := QuadraticKnapsackInstance) [true] = none := rfl
  simp [quadraticKnapsackDec, h]

end MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack
