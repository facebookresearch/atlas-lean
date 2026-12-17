/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeParallelPrecedenceMakespanInstance) :
    multipurposeParallelPrecedenceMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelPrecedenceMakespanFeasible i := by
  simp [multipurposeParallelPrecedenceMakespanDec, bitDecode_bitEncode]

/-- No pairs give no precedence cycle. -/
private theorem precWellFormed_nil (n : ℕ) : PrecWellFormed n [] :=
  ⟨by simp, fun j h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [Prec] at hc⟩

/-- Pairs that all go from a smaller to a larger job give no precedence cycle. -/
private theorem precWellFormed_of_increasing (n : ℕ) (A : List (ℕ × ℕ))
    (hA : ∀ a ∈ A, a.1 < n ∧ a.2 < n) (h : ∀ a ∈ A, a.1 < a.2) : PrecWellFormed n A := by
  refine ⟨hA, fun j hj => ?_⟩
  have key : ∀ a b : Fin n, Relation.TransGen (Prec A) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key j j hj)

/-- One machine `1`, two unit jobs `0 → 1`, and the bound `K`. -/
private abbrev chain (K : ℕ) : MultipurposeParallelPrecedenceMakespanInstance :=
  ((1, [[(1, [1])], [(1, [1])]], K), [(0, 1)])

/-- `chain K` is well formed. -/
private theorem chain_wellFormed (K : ℕ) : WellFormed (chain K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [chain, MPMWellFormed]
  · decide
  · decide
  · decide
  · exact precWellFormed_of_increasing 2 _ (by decide) (by decide)

/-- Job `0` at `0` and job `1` at `1`: makespan `2`. -/
private theorem chain_two_feasible : MultipurposeParallelPrecedenceMakespanFeasible (chain 2) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    unfold Prec opLength; decide, by unfold opLength; decide⟩

/-- Job `1` waits for job `0`, so it completes at `2` or later. -/
private theorem chain_one_infeasible :
    ¬ MultipurposeParallelPrecedenceMakespanFeasible (chain 1) := by
  rintro ⟨a, σ, -, hprec, hK⟩
  have hl : ∀ t, opLength (chain 1).1 t = 1 := by unfold opLength; decide
  have hp := hprec ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    (by simp [Prec])
  have k1 := hK ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  rw [hl] at hp k1
  change _ ≤ 1 at k1
  omega

/-- The decision problem accepts the encoding of `chain 2`. -/
example : multipurposeParallelPrecedenceMakespanDec (bitEncode (chain 2)) = true := by
  simp [multipurposeParallelPrecedenceMakespanDec, bitDecode_bitEncode, chain_wellFormed,
    chain_two_feasible]

/-- It rejects the encoding of the well-formed instance `chain 1`. -/
example : WellFormed (chain 1) ∧
    multipurposeParallelPrecedenceMakespanDec (bitEncode (chain 1)) = false :=
  ⟨chain_wellFormed 1, by
    simp [multipurposeParallelPrecedenceMakespanDec, bitDecode_bitEncode, chain_one_infeasible]⟩

/-- Machines are numbered from `1`: machine `0` is rejected. -/
example : ¬ WellFormed ((1, [[(1, [0])]], 1), []) := fun h => absurd h.2.1 (by
  unfold MPMWellFormed; decide)

/-- Malformed: a job of length `2`. The feasibility predicate alone accepts the instance. -/
example : MultipurposeParallelPrecedenceMakespanFeasible ((1, [[(2, [1])]], 2), []) ∧
    ¬ WellFormed (((1, [[(2, [1])]], 2), []) : MultipurposeParallelPrecedenceMakespanInstance) := by
  refine ⟨⟨fun _ => 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelPrecedenceMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelPrecedenceMakespanInstance) [true] = none := rfl
  simp [multipurposeParallelPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan
