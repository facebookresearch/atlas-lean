/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance
  PrecedenceConstrainedSchedulingFeasible Task taskLength Prec running)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    twoProcessorPrecedenceSchedulingLengthsOneTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  simp [twoProcessorPrecedenceSchedulingLengthsOneTwoDec, bitDecode_bitEncode]

/-- Tasks of lengths `2` and `1`, two processors, the pairs `P`, deadline `D`. -/
private abbrev two (P : List (ℕ × ℕ)) (D : ℕ) : PrecedenceConstrainedSchedulingInstance :=
  ([2, 1], 2, P, D)

/-- Two tasks never exceed two processors. -/
private theorem two_card (P : List (ℕ × ℕ)) (D : ℕ) (σ : Task (two P D) → ℕ) (u : ℕ) :
    (running (two P D) σ u).card ≤ (two P D).2.1 :=
  (Finset.card_le_univ _).trans (by simp)

private theorem chain_wellFormed (D : ℕ) (hD : 0 < D) : WellFormed (two [(0, 1)] D) := by
  refine ⟨by simp, rfl, by simp, { irrefl := fun a h => ?_, trans := fun a b c h1 h2 => ?_ },
    hD⟩
  · simp [Prec] at h; omega
  · simp [Prec] at h1 h2; omega

/-- Task `1` follows task `0`, which runs on `[0, 2)`, and ends at `3`. -/
private theorem chain_three : PrecedenceConstrainedSchedulingFeasible (two [(0, 1)] 3) :=
  ⟨fun t => if t.1 = 0 then 0 else 2, two_card _ _ _, by unfold taskLength; decide,
    by unfold Prec taskLength; decide⟩

/-- Task `1` cannot start before `2`, so it misses the deadline `2`. -/
private theorem chain_two : ¬ PrecedenceConstrainedSchedulingFeasible (two [(0, 1)] 2) := by
  rintro ⟨σ, -, hD, hP⟩
  have h := hP ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec])
  have e := hD ⟨1, by decide⟩
  change σ _ + 2 ≤ σ _ at h
  change σ _ + 1 ≤ 2 at e
  omega

/-- The decision problem accepts the encoding of the pair `0 < 1` with deadline `3`. -/
example : twoProcessorPrecedenceSchedulingLengthsOneTwoDec (bitEncode (two [(0, 1)] 3)) = true := by
  simp [twoProcessorPrecedenceSchedulingLengthsOneTwoDec, bitDecode_bitEncode,
    chain_wellFormed 3 (by decide), chain_three]

/-- It rejects the encoding of the well-formed instance with deadline `2`. -/
example : WellFormed (two [(0, 1)] 2) ∧
    twoProcessorPrecedenceSchedulingLengthsOneTwoDec (bitEncode (two [(0, 1)] 2)) = false :=
  ⟨chain_wellFormed 2 (by decide), by
    simp [twoProcessorPrecedenceSchedulingLengthsOneTwoDec, bitDecode_bitEncode, chain_two]⟩

/-- Malformed: a task of length `3`, though it fits by `3`. -/
example : PrecedenceConstrainedSchedulingFeasible ([3], 2, [], 3) ∧
    ¬ WellFormed (([3], 2, [], 3) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨⟨fun _ => 0, fun _ => (Finset.card_le_univ _).trans (by simp), by unfold taskLength; decide,
    by unfold Prec; decide⟩, fun h => absurd (h.1 3 (by simp)) (by decide)⟩

/-- Malformed: three processors. -/
example : ¬ WellFormed (([1], 3, [], 1) : PrecedenceConstrainedSchedulingInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorPrecedenceSchedulingLengthsOneTwoDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [twoProcessorPrecedenceSchedulingLengthsOneTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo
