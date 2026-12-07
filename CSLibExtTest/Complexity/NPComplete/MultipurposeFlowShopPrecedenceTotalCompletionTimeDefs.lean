/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed PrecedenceWellFormed
  IsPrecedenceSchedule completionTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) :
    multipurposeFlowShopPrecedenceTotalCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible i := by
  simp [multipurposeFlowShopPrecedenceTotalCompletionTimeDec, bitDecode_bitEncode]

/-- The single pair `0 → 1` is a strict order. -/
private theorem strictOrder_arc (n : ℕ) :
    IsStrictOrder (Fin n) (MultipurposeFlowShopPrecedenceMakespan.Prec [(0, 1)]) where
  irrefl a h := by simp [MultipurposeFlowShopPrecedenceMakespan.Prec] at h; omega
  trans a b c h h' := by simp [MultipurposeFlowShopPrecedenceMakespan.Prec] at h h'; omega

/-- Two unit jobs `0 → 1` on one machine, one stage, and the bound `K`. -/
private abbrev chain (K : ℕ) : MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance :=
  (1, [[0]], [[1], [1]], [(0, 1)], K)

/-- `chain K` is well formed. -/
private theorem chain_wellFormed (K : ℕ) : WellFormed (chain K) := by
  refine ⟨?_, ?_, ?_, ⟨?_, strictOrder_arc 2⟩⟩ <;> dsimp only [chain, StagesWellFormed] <;> decide

/-- Job `0` at time `0`, job `1` at time `1`: completion times `1 + 2 = 3`. -/
private theorem chain_three_feasible :
    MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible (chain 3) :=
  ⟨fun j _ => j, fun _ _ => 0, by
    unfold IsPrecedenceSchedule MultipurposeFlowShopPrecedenceMakespan.IsMPMFlowShopSchedule
      completionTime MultipurposeFlowShopPrecedenceMakespan.Prec
    decide, by unfold completionTime; decide⟩

/-- Job `0` completes at `1` or later and job `1` starts after it, so the completion times sum to
`3` or more. -/
private theorem chain_two_infeasible :
    ¬ MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible (chain 2) := by
  rintro ⟨σ, a, ⟨-, hprec⟩, hs⟩
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have c1 : σ 1 0 + 1 ≤ completionTime (fun _ _ => 1) σ 1 :=
    Finset.le_sup (f := fun s => σ 1 s + 1) (Finset.mem_univ 0)
  have hp := hprec 0 1 (by simp [MultipurposeFlowShopPrecedenceMakespan.Prec]) 0
  have hsum := (Finset.sum_le_sum_of_subset (f := fun j => completionTime (fun _ _ => 1) σ j)
    (Finset.subset_univ {0, 1})).trans hs
  rw [Finset.sum_pair (by decide)] at hsum
  change _ ≤ 2 at hsum
  omega

/-- The decision problem accepts the encoding of `chain 3`. -/
example : multipurposeFlowShopPrecedenceTotalCompletionTimeDec (bitEncode (chain 3)) = true := by
  simp [multipurposeFlowShopPrecedenceTotalCompletionTimeDec, bitDecode_bitEncode,
    chain_wellFormed, chain_three_feasible]

/-- It rejects the encoding of the well-formed instance `chain 2`. -/
example : WellFormed (chain 2) ∧
    multipurposeFlowShopPrecedenceTotalCompletionTimeDec (bitEncode (chain 2)) = false :=
  ⟨chain_wellFormed 2, by
    simp [multipurposeFlowShopPrecedenceTotalCompletionTimeDec, bitDecode_bitEncode,
      chain_two_infeasible]⟩

/-- Malformed: a processing time `2`. The feasibility predicate uses unit times and accepts the
instance; `WellFormed` rejects it. -/
example : MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible
      (1, [[0]], [[2], [1]], [(0, 1)], 3) ∧
    ¬ WellFormed ((1, [[0]], [[2], [1]], [(0, 1)], 3) :
      MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) := by
  refine ⟨chain_three_feasible, fun h => absurd h.2.2.1 (by decide)⟩

/-- Malformed: an empty machine set. -/
example : ¬ WellFormed ((1, [[]], [], [], 0) :
    MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeFlowShopPrecedenceTotalCompletionTimeDec [true] = false := by
  have h :
      bitDecode (α := MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance) [true] = none :=
    rfl
  simp [multipurposeFlowShopPrecedenceTotalCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime
