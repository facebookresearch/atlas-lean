/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan
  (TwoProcessorUnitDedicatedChainsInstance WellFormed IsSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorUnitDedicatedChainsInstance) :
    twoProcessorUnitDedicatedChainsTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitDedicatedChainsTotalCompletionFeasible i := by
  simp [twoProcessorUnitDedicatedChainsTotalCompletionDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (i : ℕ) :
    ¬ Relation.TransGen (fun i j => (i, j) ∈ l) i i := by
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ l) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hi => lt_irrefl i (key i i hi)

/-- Two unit tasks on processors `f₀` and `f₁` of two, arcs `arcs`, total-completion bound
`K`. -/
private abbrev two (f₀ f₁ : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorUnitDedicatedChainsInstance :=
  ((2, [f₀, f₁], K), arcs)

private theorem chain_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (two [0] [1] [(0, 1)] K) :=
  ⟨⟨Nat.two_pos, by simp, hK⟩, rfl, by simp, by simp, by simp, by simp,
    acyclic_of_lt _ (by simp)⟩

/-- Task `1` follows task `0`: completions `1` and `2`, total `3`. -/
private theorem chain_three : TwoProcessorUnitDedicatedChainsTotalCompletionFeasible
    (two [0] [1] [(0, 1)] 3) :=
  ⟨fun j => j.1, by unfold IsSchedule; decide, by decide⟩

/-- The arc forces task `1` to complete at `2` or later, so the total is at least `3`. -/
private theorem chain_two : ¬ TwoProcessorUnitDedicatedChainsTotalCompletionFeasible
    (two [0] [1] [(0, 1)] 2) := by
  rintro ⟨s, ⟨-, harc⟩, hK⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp)
  change ∑ j : Fin 2, (s j + 1) ≤ 2 at hK
  rw [Fin.sum_univ_two] at hK
  change s ⟨0, by decide⟩ + 1 + (s ⟨1, by decide⟩ + 1) ≤ 2 at hK
  omega

/-- Without the arc both tasks complete at `1`: total `2`. -/
example : TwoProcessorUnitDedicatedChainsTotalCompletionFeasible (two [0] [1] [] 2) :=
  ⟨fun _ => 0, by unfold IsSchedule; decide, by decide⟩

/-- The decision problem accepts the encoding of the chain with bound `3`. -/
example : twoProcessorUnitDedicatedChainsTotalCompletionDec
    (bitEncode (two [0] [1] [(0, 1)] 3)) = true := by
  simp [twoProcessorUnitDedicatedChainsTotalCompletionDec, bitDecode_bitEncode,
    chain_wellFormed 3 (by decide), chain_three]

/-- It rejects the encoding of the well-formed chain with bound `2`. -/
example : WellFormed (two [0] [1] [(0, 1)] 2) ∧
    twoProcessorUnitDedicatedChainsTotalCompletionDec (bitEncode (two [0] [1] [(0, 1)] 2)) =
      false :=
  ⟨chain_wellFormed 2 (by decide), by
    simp [twoProcessorUnitDedicatedChainsTotalCompletionDec, bitDecode_bitEncode, chain_two]⟩

/-- Malformed: a processor listed twice, though the tasks complete at `1` each. -/
example : TwoProcessorUnitDedicatedChainsTotalCompletionFeasible (two [0, 0] [1] [] 2) ∧
    ¬ WellFormed (two [0, 0] [1] [] 2) :=
  ⟨⟨fun _ => 0, by unfold IsSchedule; decide, by decide⟩,
    fun h => absurd (h.1.2.1 [0, 0] (by simp)).2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitDedicatedChainsTotalCompletionDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) [true] = none := rfl
  simp [twoProcessorUnitDedicatedChainsTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion
