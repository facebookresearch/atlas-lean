/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job Arc WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorUnitFlowShopChainsTardinessInstance) :
    unitFlowShopChainsWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitFlowShopChainsWeightedCompletionFeasible i := by
  simp [unitFlowShopChainsWeightedCompletionDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt {n : ℕ} (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (j : Fin n) :
    ¬ Relation.TransGen (fun j k : Fin n => ((j : ℕ), (k : ℕ)) ∈ l) j j := by
  have key : ∀ a b : Fin n,
      Relation.TransGen (fun j k : Fin n => ((j : ℕ), (k : ℕ)) ∈ l) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hj => lt_irrefl _ (key j j hj)

/-- `IsUnitFlowShopSchedule` unfolds to decidable conditions. -/
private theorem sched_iff {n : ℕ} (t : Fin n → ℕ) (σ : Fin 2 → Fin n → ℕ) :
    IsUnitFlowShopSchedule t σ ↔
      (∀ m, Function.Injective (σ m) ∧ ∀ a b, σ m b < σ m a → σ m b + 1 ≤ σ m a) ∧
        ∀ j, σ 0 j + 1 + t j ≤ σ 1 j :=
  Iff.rfl

/-- Two jobs of weight `1`, arcs `arcs`, weighted-completion bound `K`. -/
private abbrev two (arcs : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorUnitFlowShopChainsTardinessInstance :=
  ([1, 1], arcs, K)

private theorem chain_wellFormed (K : ℕ) : WellFormed (two [(0, 1)] K) :=
  ⟨by simp, by simp, by simp, acyclic_of_lt _ (by simp)⟩

/-- Job `1` starts on `M₁` when job `0` leaves `M₂`: completions `2` and `4`, total `6`. -/
private theorem chain_six : UnitFlowShopChainsWeightedCompletionFeasible (two [(0, 1)] 6) :=
  ⟨fun m j => 2 * j.1 + m.1, by rw [sched_iff]; unfold Function.Injective; decide,
    by unfold Arc; decide, by unfold weight; decide⟩

/-- The arc forces job `1` to complete at `4` or later, so the total is at least `6`. -/
private theorem chain_five : ¬ UnitFlowShopChainsWeightedCompletionFeasible (two [(0, 1)] 5) := by
  rintro ⟨σ, hs, harc, hK⟩
  rw [sched_iff] at hs
  have o0 := hs.2 ⟨0, by decide⟩
  have o1 := hs.2 ⟨1, by decide⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Arc])
  change σ 0 _ + 1 + 0 ≤ σ 1 _ at o0 o1
  change ∑ j : Fin 2, weight (two [(0, 1)] 5) j * (σ 1 j + 1) ≤ 5 at hK
  rw [Fin.sum_univ_two] at hK
  change 1 * (σ 1 ⟨0, by decide⟩ + 1) + 1 * (σ 1 ⟨1, by decide⟩ + 1) ≤ 5 at hK
  omega

/-- Without the arc the jobs overlap: completions `2` and `3`, total `5`. -/
example : UnitFlowShopChainsWeightedCompletionFeasible (two [] 5) :=
  ⟨fun m j => j.1 + m.1, by rw [sched_iff]; unfold Function.Injective; decide,
    by unfold Arc; decide, by unfold weight; decide⟩

/-- The decision problem accepts the encoding of the chain with bound `6`. -/
example : unitFlowShopChainsWeightedCompletionDec (bitEncode (two [(0, 1)] 6)) = true := by
  simp [unitFlowShopChainsWeightedCompletionDec, bitDecode_bitEncode, chain_wellFormed,
    chain_six]

/-- It rejects the encoding of the well-formed chain with bound `5`. -/
example : WellFormed (two [(0, 1)] 5) ∧
    unitFlowShopChainsWeightedCompletionDec (bitEncode (two [(0, 1)] 5)) = false :=
  ⟨chain_wellFormed 5, by
    simp [unitFlowShopChainsWeightedCompletionDec, bitDecode_bitEncode, chain_five]⟩

/-- Malformed: the cycle `0 → 1 → 0`. -/
example : ¬ WellFormed (two [(0, 1), (1, 0)] 9) := fun h =>
  h.2.2.2 ⟨0, by decide⟩ (.tail (b := ⟨1, by decide⟩) (.single (by simp [Arc])) (by simp [Arc]))

/-- Malformed: the arc `(0, 5)` names a missing job, so it constrains nothing. -/
example : UnitFlowShopChainsWeightedCompletionFeasible ([1], [(0, 5)], 2) ∧
    ¬ WellFormed (([1], [(0, 5)], 2) : TwoProcessorUnitFlowShopChainsTardinessInstance) :=
  ⟨⟨fun m _ => m.1, by rw [sched_iff]; unfold Function.Injective; decide, by unfold Arc; decide,
    by unfold weight; decide⟩, fun h => absurd (h.1 (0, 5) (by simp)).2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitFlowShopChainsWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitFlowShopChainsTardinessInstance) [true] = none := rfl
  simp [unitFlowShopChainsWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion
