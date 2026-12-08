/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopTransportationDelaysReleaseTimesInstance) :
    unitFlowShopTransportationDelaysReleaseTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitFlowShopTransportationDelaysReleaseTimesFeasible i := by
  simp [unitFlowShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode]

/-- `IsUnitFlowShopSchedule` unfolds to decidable conditions. -/
private theorem sched_iff {n : ℕ} (t : Fin n → ℕ) (σ : Fin 2 → Fin n → ℕ) :
    IsUnitFlowShopSchedule t σ ↔
      (∀ m, Function.Injective (σ m) ∧ ∀ a b, σ m b < σ m a → σ m b + 1 ≤ σ m a) ∧
        ∀ j, σ 0 j + 1 + t j ≤ σ 1 j :=
  Iff.rfl

/-- One job released at `1` with no delay, total-completion bound `K`. -/
private abbrev one (K : ℕ) : UnitFlowShopTransportationDelaysReleaseTimesInstance := ([(1, 0)], K)

/-- Every instance is well formed. -/
example (i : UnitFlowShopTransportationDelaysReleaseTimesInstance) : WellFormed i := trivial

/-- The job starts on `M₁` at its release date `1` and completes at `3`. -/
private theorem one_three : UnitFlowShopTransportationDelaysReleaseTimesFeasible (one 3) :=
  ⟨fun m _ => 1 + m.1, by rw [sched_iff]; unfold Function.Injective delay; decide,
    by unfold releaseDate; decide, by decide⟩

/-- The release date keeps the completion at `3` or later. -/
private theorem one_two : ¬ UnitFlowShopTransportationDelaysReleaseTimesFeasible (one 2) := by
  rintro ⟨σ, hs, hr, hK⟩
  rw [sched_iff] at hs
  have h := hs.2 ⟨0, by decide⟩
  have r := hr ⟨0, by decide⟩
  change σ 0 _ + 1 + 0 ≤ σ 1 _ at h
  change 1 ≤ σ 0 _ at r
  change ∑ j : Fin 1, (σ 1 j + 1) ≤ 2 at hK
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hK
  change σ 1 ⟨0, by decide⟩ + 1 ≤ 2 at hK
  omega

/-- A delay `2` adds two idle units between the machines. -/
example : UnitFlowShopTransportationDelaysReleaseTimesFeasible ([(0, 2)], 4) :=
  ⟨fun m _ => 3 * m.1, by rw [sched_iff]; unfold Function.Injective delay; decide,
    by unfold releaseDate; decide, by decide⟩

/-- The decision problem accepts `one 3` and rejects `one 2`. -/
example : unitFlowShopTransportationDelaysReleaseTimesDec (bitEncode (one 3)) = true ∧
    unitFlowShopTransportationDelaysReleaseTimesDec (bitEncode (one 2)) = false :=
  ⟨by simp [unitFlowShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode, WellFormed,
    one_three], by
    simp [unitFlowShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode, one_two]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitFlowShopTransportationDelaysReleaseTimesDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance) [true] =
      none := rfl
  simp [unitFlowShopTransportationDelaysReleaseTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes
