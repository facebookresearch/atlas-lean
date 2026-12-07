/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreePartiallyOrderedKnapsackDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TreePartiallyOrderedKnapsack

open MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack
  (PartiallyOrderedKnapsackInstance Precedes PartiallyOrderedKnapsackFeasible size value)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartiallyOrderedKnapsackInstance) :
    treePartiallyOrderedKnapsackDec (bitEncode i) = true ↔
      WellFormed i ∧ PartiallyOrderedKnapsackFeasible i := by
  simp [treePartiallyOrderedKnapsackDec, bitDecode_bitEncode]

/-- Two elements of (size, value) `(1, 1)` and `(2, 3)`, with `u₀ < u₁`, and bounds `B`, `K`. -/
private abbrev chain (B K : ℕ) : PartiallyOrderedKnapsackInstance :=
  ([(1, 1), (2, 3)], [(0, 1)], B, K)

/-- The chain is well formed for positive bounds: `u₀ < u₁` is a strict order and a tree with
root `u₀`. -/
private theorem chain_wellFormed (B K : ℕ) (hB : 0 < B) (hK : 0 < K) : WellFormed (chain B K) := by
  have hso : IsStrictOrder (Fin (chain B K).1.length) (Precedes (chain B K)) :=
    { irrefl := fun a h => by
        simp only [Precedes, List.mem_singleton, Prod.mk.injEq] at h; omega
      trans := fun a b c h₁ h₂ => by
        simp only [Precedes, List.mem_singleton, Prod.mk.injEq] at h₁ h₂; omega }
  refine ⟨⟨by dsimp only; decide, hso, by dsimp only; decide, hB, hK⟩, ?_, ?_⟩
  · intro u a b
    unfold Precedes
    dsimp only
    fin_cases u <;> fin_cases a <;> fin_cases b <;> simp
  · exact ⟨⟨0, Nat.two_pos⟩, by unfold Precedes; dsimp only; decide⟩

/-- The decision problem accepts the chain with `B = 3` and `K = 4`: take both elements. -/
example : treePartiallyOrderedKnapsackDec (bitEncode (chain 3 4)) = true := by
  have hf : PartiallyOrderedKnapsackFeasible (chain 3 4) := by
    unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide
  simp [treePartiallyOrderedKnapsackDec, bitDecode_bitEncode,
    chain_wellFormed 3 4 (by decide) (by decide), hf]

/-- With `B = 2` and `K = 3`, `u₁` needs `u₀`, and the pair is too large: rejected. -/
example : WellFormed (chain 2 3) ∧
    treePartiallyOrderedKnapsackDec (bitEncode (chain 2 3)) = false := by
  have hf : ¬ PartiallyOrderedKnapsackFeasible (chain 2 3) := by
    unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide
  exact ⟨chain_wellFormed 2 3 (by decide) (by decide),
    by simp [treePartiallyOrderedKnapsackDec, bitDecode_bitEncode, hf]⟩

/-- Without an order there is no root: the parent accepts `u₁` alone for `B = 2`, `K = 3`, but
the tree clause rejects the instance. -/
example : PartiallyOrderedKnapsackFeasible ([(1, 1), (2, 3)], [], 2, 3) ∧
    ¬ IsTreeOrder (([(1, 1), (2, 3)], [], 2, 3) : PartiallyOrderedKnapsackInstance) := by
  refine ⟨by unfold PartiallyOrderedKnapsackFeasible Precedes size value; decide, ?_⟩
  rintro ⟨-, r, hr⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin 2, u ≠ r := ⟨r + 1, by fin_cases r <;> decide⟩
  simpa [Precedes] using hr u hu

/-- A diamond `u₀ < u₁, u₂ < u₃` has a root, but `u₃` has the incomparable predecessors `u₁` and
`u₂`: not a tree order. -/
example : ¬ IsTreeOrder (([(1, 1), (1, 1), (1, 1), (1, 1)],
    [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)], 4, 4) : PartiallyOrderedKnapsackInstance) := by
  rintro ⟨h, -⟩
  have := h ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by simp [Precedes]) (by simp [Precedes])
  simp [Precedes] at this

/-- A lone continuation bit is a truncated instance encoding. -/
example : treePartiallyOrderedKnapsackDec [true] = false := by
  have h : bitDecode (α := PartiallyOrderedKnapsackInstance) [true] = none := rfl
  simp [treePartiallyOrderedKnapsackDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreePartiallyOrderedKnapsack
