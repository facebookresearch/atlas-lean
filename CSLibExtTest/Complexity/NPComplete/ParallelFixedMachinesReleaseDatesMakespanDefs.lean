/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespanDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespan

open MultiprocessorScheduling (MultiprocessorSchedulingInstance Task taskLength running)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (m : ℕ) (i : ParallelFixedMachinesReleaseDatesMakespanInstance) :
    parallelFixedMachinesReleaseDatesMakespanDec m (bitEncode i) = true ↔
      WellFormed m i ∧ ParallelFixedMachinesReleaseDatesMakespanFeasible i := by
  simp [parallelFixedMachinesReleaseDatesMakespanDec, bitDecode_bitEncode]

/-- One unit task released at `r` on one processor, deadline `D`. -/
private abbrev one (r D : ℕ) : ParallelFixedMachinesReleaseDatesMakespanInstance :=
  (([1], 1, D), [r])

/-- With one task, at most one task runs at any time. -/
private theorem one_card (r D : ℕ) (σ : Task (one r D).1 → ℕ) (u : ℕ) :
    (running (one r D).1 σ u).card ≤ (one r D).1.2.1 :=
  (Finset.card_le_univ _).trans (by simp)

/-- The release date `r(t)` reads the list, and `0` past its end. -/
example : releaseDate (one 3 5) ⟨0, by decide⟩ = 3 ∧
    releaseDate (([1], 1, 5), []) ⟨0, by decide⟩ = 0 := ⟨rfl, rfl⟩

/-- Started at its release date `1`, the task completes at `2`. -/
private theorem one_feasible : ParallelFixedMachinesReleaseDatesMakespanFeasible (one 1 2) :=
  ⟨fun _ => 1, one_card 1 2 _, fun t => by fin_cases t; decide, fun t => by fin_cases t; decide⟩

/-- Released at `1`, the task cannot complete by `1`. -/
private theorem one_late : ¬ ParallelFixedMachinesReleaseDatesMakespanFeasible (one 1 1) := by
  rintro ⟨σ, -, hr, hD⟩
  have h1 := hr ⟨0, by decide⟩
  have h2 := hD ⟨0, by decide⟩
  change 1 ≤ σ _ at h1
  change σ _ + 1 ≤ 1 at h2
  omega

/-- The decision problem for `m = 1` accepts the encoding of `one 1 2`; for `m = 2` it rejects
it, since the instance has one processor. -/
example : parallelFixedMachinesReleaseDatesMakespanDec 1 (bitEncode (one 1 2)) = true ∧
    parallelFixedMachinesReleaseDatesMakespanDec 2 (bitEncode (one 1 2)) = false := by
  have hw : WellFormed 1 (one 1 2) := by
    unfold WellFormed MultiprocessorScheduling.WellFormed; decide
  have hw2 : ¬ WellFormed 2 (one 1 2) := by
    unfold WellFormed MultiprocessorScheduling.WellFormed; decide
  exact ⟨by simp [parallelFixedMachinesReleaseDatesMakespanDec, bitDecode_bitEncode, hw,
    one_feasible], by simp [parallelFixedMachinesReleaseDatesMakespanDec, bitDecode_bitEncode, hw2]⟩

/-- It rejects the encoding of the well-formed instance `one 1 1`. -/
example : WellFormed 1 (one 1 1) ∧
    parallelFixedMachinesReleaseDatesMakespanDec 1 (bitEncode (one 1 1)) = false := by
  refine ⟨by unfold WellFormed MultiprocessorScheduling.WellFormed; decide, ?_⟩
  simp [parallelFixedMachinesReleaseDatesMakespanDec, bitDecode_bitEncode, one_late]

/-- Malformed: no release date listed, which reads as `0` and makes the instance feasible. -/
example : ParallelFixedMachinesReleaseDatesMakespanFeasible (([1], 1, 1), []) ∧
    ¬ WellFormed 1 (([1], 1, 1), []) := by
  refine ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp),
    fun t => by fin_cases t; decide, fun t => by fin_cases t; decide⟩, ?_⟩
  unfold WellFormed MultiprocessorScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (m : ℕ) : parallelFixedMachinesReleaseDatesMakespanDec m [true] = false := by
  have h : bitDecode (α := ParallelFixedMachinesReleaseDatesMakespanInstance) [true] = none := rfl
  simp [parallelFixedMachinesReleaseDatesMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespan
