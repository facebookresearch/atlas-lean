/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelaysDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PrecedenceConstrainedSequencingWithDelaysInstance) :
    precedenceConstrainedSequencingWithDelaysDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSequencingWithDelaysFeasible i := by
  simp [precedenceConstrainedSequencingWithDelaysDec, bitDecode_bitEncode]

/-- Task `0` with delay `d` precedes task `1`; delay bound `1`, finish-time bound `K`. -/
private abbrev chain (d K : ℕ) : PrecedenceConstrainedSequencingWithDelaysInstance :=
  ([d, 0], [(0, 1)], 1, K)

/-- The one edge `0 → 1` admits no cycle. -/
private theorem chain_acyclic (d K : ℕ) (t : Task (chain d K)) :
    ¬ Relation.TransGen (Edge (chain d K)) t t := by
  have harc : ∀ a b, Edge (chain d K) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    simpa [Edge] using h
  intro h
  have : ∀ a b, Relation.TransGen (Edge (chain d K)) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    induction h with
    | single h => exact harc _ _ h
    | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩
  have := this t t h
  omega

private theorem chain_wellFormed (d K : ℕ) (hd : d ≤ 1) (hK : 0 < K) :
    WellFormed (chain d K) :=
  ⟨by simp, chain_acyclic d K, Nat.one_pos, by simp [hd], hK⟩

/-- With delay `1`, task `1` starts at `2` and finishes by `3`. -/
private theorem delay_three : PrecedenceConstrainedSequencingWithDelaysFeasible (chain 1 3) :=
  ⟨![0, 2], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Edge delay; decide, by decide⟩

/-- With delay `1`, task `1` cannot finish by `2`. -/
private theorem delay_two : ¬ PrecedenceConstrainedSequencingWithDelaysFeasible (chain 1 2) := by
  rintro ⟨σ, -, hd, hK⟩
  have h := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Edge])
  have h1 := hK ⟨1, by decide⟩
  change σ _ + 1 < σ _ at h
  change σ _ + 1 ≤ 2 at h1
  omega

/-- With delay `0`, task `1` may follow at once and finish by `2`. -/
example : PrecedenceConstrainedSequencingWithDelaysFeasible (chain 0 2) :=
  ⟨![0, 1], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Edge delay; decide, by decide⟩

/-- The decision problem accepts the encoding of `chain 1 3`. -/
example : precedenceConstrainedSequencingWithDelaysDec (bitEncode (chain 1 3)) = true := by
  simp [precedenceConstrainedSequencingWithDelaysDec, bitDecode_bitEncode,
    chain_wellFormed 1 3 le_rfl (by decide), delay_three]

/-- It rejects the encoding of the well-formed instance `chain 1 2`. -/
example : WellFormed (chain 1 2) ∧
    precedenceConstrainedSequencingWithDelaysDec (bitEncode (chain 1 2)) = false :=
  ⟨chain_wellFormed 1 2 le_rfl (by decide), by
    simp [precedenceConstrainedSequencingWithDelaysDec, bitDecode_bitEncode, delay_two]⟩

/-- Malformed: the delay `2` exceeds `D = 1`, though without edges the task is scheduled. -/
example : PrecedenceConstrainedSequencingWithDelaysFeasible ([2], [], 1, 1) ∧
    ¬ WellFormed (([2], [], 1, 1) : PrecedenceConstrainedSequencingWithDelaysInstance) :=
  ⟨⟨![0], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Edge delay; decide, by decide⟩, fun h => absurd (h.2.2.2.1 2 (by simp)) (by decide)⟩

/-- Malformed: the cycle `0 → 1 → 0`. -/
example : ¬ WellFormed (([0, 0], [(0, 1), (1, 0)], 1, 3) :
    PrecedenceConstrainedSequencingWithDelaysInstance) :=
  fun h => h.2.1 ⟨0, by decide⟩ (.tail (b := ⟨1, by decide⟩) (.single (by simp [Edge]))
    (by simp [Edge]))

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceConstrainedSequencingWithDelaysDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSequencingWithDelaysInstance) [true] = none := rfl
  simp [precedenceConstrainedSequencingWithDelaysDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays
