/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartiallyOrderedKnapsackInstance) :
    partiallyOrderedKnapsackDec (bitEncode i) = true ↔
      WellFormed i ∧ PartiallyOrderedKnapsackFeasible i := by
  simp [partiallyOrderedKnapsackDec, bitDecode_bitEncode]

/-- Two elements of (size, value) `(1, 1)` and `(2, 3)`, with `u₀ < u₁`, and bounds `B`, `K`. -/
private abbrev chain (B K : ℕ) : PartiallyOrderedKnapsackInstance :=
  ([(1, 1), (2, 3)], [(0, 1)], B, K)

/-- The single pair `u₀ < u₁` is a strict partial order on two elements. -/
private theorem chain_strictOrder (B K : ℕ) :
    IsStrictOrder (Fin (chain B K).1.length) (Precedes (chain B K)) where
  irrefl a h := by
    simp only [Precedes, List.mem_singleton, Prod.mk.injEq] at h
    omega
  trans a b c h₁ h₂ := by
    simp only [Precedes, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    omega

/-- The decision problem accepts the chain with `B = 3` and `K = 4`: take both elements. -/
example : partiallyOrderedKnapsackDec (bitEncode (chain 3 4)) = true := by
  have hw : WellFormed (chain 3 4) :=
    ⟨by decide, chain_strictOrder 3 4, by decide, by decide, by decide⟩
  have hf : PartiallyOrderedKnapsackFeasible (chain 3 4) := by
    unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide
  simp [partiallyOrderedKnapsackDec, bitDecode_bitEncode, hw, hf]

/-- With `B = 2` and `K = 3` the order matters: `u₁` alone would fit, but it needs `u₀`, and
`{u₀, u₁}` has size `3 > 2`. -/
private theorem chain_infeasible : ¬ PartiallyOrderedKnapsackFeasible (chain 2 3) := by
  unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide

/-- The decision problem rejects the well-formed chain with `B = 2` and `K = 3`. -/
example : WellFormed (chain 2 3) ∧ partiallyOrderedKnapsackDec (bitEncode (chain 2 3)) = false := by
  refine ⟨⟨by decide, chain_strictOrder 2 3, by decide, by decide, by decide⟩, ?_⟩
  simp [partiallyOrderedKnapsackDec, bitDecode_bitEncode, chain_infeasible]

/-- Without the order the same elements are feasible for `B = 2`, `K = 3`: take `u₁` alone. -/
example : PartiallyOrderedKnapsackFeasible ([(1, 1), (2, 3)], [], 2, 3) := by
  unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide

/-- A zero size is malformed, although the element then fits any bound. -/
example : PartiallyOrderedKnapsackFeasible ([(0, 1)], [], 1, 1) ∧
    ¬ WellFormed (([(0, 1)], [], 1, 1) : PartiallyOrderedKnapsackInstance) := by
  refine ⟨by unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide, ?_⟩
  rintro ⟨-, -, h, -⟩
  exact absurd (h (0, 1) (by simp)).1 (by decide)

/-- A cycle `u₀ < u₁ < u₀` is not a strict order: transitivity would give `u₀ < u₀`. -/
example : ¬ WellFormed (([(1, 1), (1, 1)], [(0, 1), (1, 0)], 2, 2) :
    PartiallyOrderedKnapsackInstance) := by
  rintro ⟨-, h, -⟩
  exact h.irrefl ⟨0, by decide⟩ (h.trans _ ⟨1, by decide⟩ _ (by simp [Precedes])
    (by simp [Precedes]))

/-- An order pair naming a missing element is malformed. -/
example : ¬ WellFormed (([(1, 1)], [(0, 1)], 1, 1) : PartiallyOrderedKnapsackInstance) := by
  rintro ⟨h, -⟩
  exact absurd (h (0, 1) (by simp)).2 (by decide)

/-- The bounds must be positive. -/
example : ¬ WellFormed (([(1, 1)], [], 0, 1) : PartiallyOrderedKnapsackInstance) ∧
    ¬ WellFormed (([(1, 1)], [], 1, 0) : PartiallyOrderedKnapsackInstance) :=
  ⟨fun h => absurd h.2.2.2.1 (by decide), fun h => absurd h.2.2.2.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : partiallyOrderedKnapsackDec [true] = false := by
  have h : bitDecode (α := PartiallyOrderedKnapsackInstance) [true] = none := rfl
  simp [partiallyOrderedKnapsackDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack
