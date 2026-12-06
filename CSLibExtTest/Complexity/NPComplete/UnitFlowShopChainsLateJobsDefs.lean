/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job dueDate Arc WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorUnitFlowShopChainsTardinessInstance) :
    unitFlowShopChainsLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitFlowShopChainsLateJobsFeasible i := by
  simp [unitFlowShopChainsLateJobsDec, bitDecode_bitEncode]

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

/-- Two jobs due at `d₀` and `d₁`, arcs `arcs`, at most `K` late jobs. -/
private abbrev two (d₀ d₁ : ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorUnitFlowShopChainsTardinessInstance :=
  ([d₀, d₁], arcs, K)

private theorem chain_wellFormed (d₀ d₁ K : ℕ) : WellFormed (two d₀ d₁ [(0, 1)] K) :=
  ⟨by simp, by simp, by simp, acyclic_of_lt _ (by simp)⟩

/-- Job `0` runs at `0` and `1`, job `1` at `2` and `3`, completing by its due date `4`. -/
private theorem chain_on_time : UnitFlowShopChainsLateJobsFeasible (two 2 4 [(0, 1)] 0) :=
  ⟨fun m j => 2 * j.1 + m.1, by rw [sched_iff]; unfold Function.Injective; decide,
    by unfold Arc; decide, by unfold dueDate; decide⟩

/-- Job `1` cannot start before `2`, so it completes at `4`, past its due date `3`. -/
private theorem chain_late : ¬ UnitFlowShopChainsLateJobsFeasible (two 2 3 [(0, 1)] 0) := by
  rintro ⟨σ, hs, harc, hK⟩
  rw [sched_iff] at hs
  have o0 := hs.2 ⟨0, by decide⟩
  have o1 := hs.2 ⟨1, by decide⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Arc])
  change σ 0 _ + 1 + 0 ≤ σ 1 _ at o0 o1
  have hm : (⟨1, by decide⟩ : Job (two 2 3 [(0, 1)] 0)) ∈ Finset.univ.filter
      (fun j => dueDate (two 2 3 [(0, 1)] 0) j < σ 1 j + 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change 3 < σ 1 _ + 1
    omega
  have := Finset.card_pos.mpr ⟨_, hm⟩
  change _ ≤ 0 at hK
  omega

/-- With one late job allowed, the same chain is accepted. -/
example : UnitFlowShopChainsLateJobsFeasible (two 2 3 [(0, 1)] 1) :=
  ⟨fun m j => 2 * j.1 + m.1, by rw [sched_iff]; unfold Function.Injective; decide,
    by unfold Arc; decide, by unfold dueDate; decide⟩

/-- The decision problem accepts the encoding of the on-time chain. -/
example : unitFlowShopChainsLateJobsDec (bitEncode (two 2 4 [(0, 1)] 0)) = true := by
  simp [unitFlowShopChainsLateJobsDec, bitDecode_bitEncode, chain_wellFormed, chain_on_time]

/-- It rejects the encoding of the well-formed chain with no late job allowed. -/
example : WellFormed (two 2 3 [(0, 1)] 0) ∧
    unitFlowShopChainsLateJobsDec (bitEncode (two 2 3 [(0, 1)] 0)) = false :=
  ⟨chain_wellFormed 2 3 0, by
    simp [unitFlowShopChainsLateJobsDec, bitDecode_bitEncode, chain_late]⟩

/-- Malformed: the arc `(0, 1)` names a missing job, so it constrains nothing and the one job is
on time. -/
example : UnitFlowShopChainsLateJobsFeasible ([2], [(0, 1)], 0) ∧
    ¬ WellFormed (([2], [(0, 1)], 0) : TwoProcessorUnitFlowShopChainsTardinessInstance) :=
  ⟨⟨fun m _ => m.1, by rw [sched_iff]; unfold Function.Injective; decide, by unfold Arc; decide,
    by unfold dueDate; decide⟩, fun h => absurd (h.1 (0, 1) (by simp)).2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitFlowShopChainsLateJobsDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitFlowShopChainsTardinessInstance) [true] = none := rfl
  simp [unitFlowShopChainsLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
