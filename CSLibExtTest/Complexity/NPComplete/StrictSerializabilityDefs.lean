/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StrictSerializabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.StrictSerializability

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule standard finalValue serial)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : StrictSerializabilityInstance) :
    strictSerializabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ StrictSerializabilityFeasible i := by
  simp [strictSerializabilityDec, bitDecode_bitEncode]

/-- `flatten` expands a step on several variables into one action per variable. -/
example : flatten [(0, [0, 1], true), (1, [2], false)] =
    [(0, 0, true), (0, 1, true), (1, 2, false)] :=
  rfl

/-- `AllBefore` holds when every step of the first transaction precedes every step of the
second. -/
example : AllBefore [(0, [0], true), (1, [1], true)] 0 1 ∧
    ¬ AllBefore [(0, [0], true), (1, [1], true), (0, [1], true)] 0 1 := by
  refine ⟨fun p q hp hq => ?_, fun h => ?_⟩
  · revert p q; decide
  · exact absurd (h ⟨2, by decide⟩ ⟨1, by decide⟩ rfl rfl) (by decide)

/-- Two blind writes on different variables, transaction `0` first. -/
private abbrev blind : StrictSerializabilityInstance := (2, [(0, [0], true), (1, [1], true)])

/-- The schedule is its own serial order `0, 1`, which respects the real-time order. -/
example : strictSerializabilityDec (bitEncode blind) = true := by
  have hs : serial (flatten blind.2) [0, 1] = flatten blind.2 := by decide
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [0, 1], by decide,
    fun x => by rw [hs], fun t ht t' ht' h => ?_⟩
  change t < 2 at ht
  change t' < 2 at ht'
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · obtain rfl | rfl : t' = 0 ∨ t' = 1 := by omega
    · exact absurd (h ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl) (by decide)
    · decide
  · obtain rfl | rfl : t' = 0 ∨ t' = 1 := by omega
    · exact absurd (h ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl) (by decide)
    · exact absurd (h ⟨1, by decide⟩ ⟨1, by decide⟩ rfl rfl) (by decide)

/-- The final values match in the order `1, 0` too, but that order puts transaction `1` before
transaction `0`, which finished first. -/
example : ¬ (∀ t < 2, ∀ t' < 2, AllBefore blind.2 t t' → [1, 0].idxOf t < [1, 0].idxOf t') := by
  intro h
  have := h 0 (by decide) 1 (by decide) (fun p q hp hq => by revert p q; decide)
  exact absurd this (by decide)

/-- `r₀(x₀) r₁(x₁) w₀(x₁) w₁(x₀)` as steps: each transaction reads what the other one writes. -/
private abbrev crossed : StrictSerializabilityInstance :=
  (2, [(0, [0], false), (1, [1], false), (0, [1], true), (1, [0], true)])

/-- No serial order has the final values of `crossed`, so it is not strictly serializable. -/
private theorem crossed_infeasible : ¬ StrictSerializabilityFeasible crossed := by
  rintro ⟨π, hπ, hfin, -⟩
  let S := flatten crossed.2
  have hlen : π.length = 2 := by simpa using hπ.length_eq
  have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hmem : ∀ a ∈ π, a < 2 := fun a ha => by simpa using hπ.subset ha
  match π, hlen, hnd, hmem, hfin with
  | [a, b], _, hnd, hmem, hfin =>
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hab : a ≠ b := by simpa using hnd
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    · have h := hfin 0
      have e₁ : finalValue S (standard S) 0 = .app 1 1 [.init 1] := by rfl
      have e₂ : finalValue (serial S [0, 1]) (standard (serial S [0, 1])) 0 =
          .app 1 1 [.app 0 1 [.init 0]] := by rfl
      rw [e₁, e₂] at h
      simp at h
    · have h := hfin 1
      have e₁ : finalValue S (standard S) 1 = .app 0 1 [.init 0] := by rfl
      have e₂ : finalValue (serial S [1, 0]) (standard (serial S [1, 0])) 1 =
          .app 0 1 [.app 1 1 [.init 1]] := by rfl
      rw [e₁, e₂] at h
      simp at h

/-- The decision problem rejects the well-formed crossed schedule. -/
example : WellFormed crossed ∧ strictSerializabilityDec (bitEncode crossed) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [strictSerializabilityDec, bitDecode_bitEncode, crossed_infeasible]⟩

/-- A step naming the same variable twice is malformed, though its schedule is its own serial
schedule. -/
example : StrictSerializabilityFeasible ((1, [(0, [0, 0], true)]) : StrictSerializabilityInstance) ∧
    ¬ WellFormed ((1, [(0, [0, 0], true)]) : StrictSerializabilityInstance) := by
  have hs : serial (flatten [(0, [0, 0], true)]) [0] = flatten [(0, [0, 0], true)] := by decide
  refine ⟨⟨[0], by decide, fun x => by rw [hs], fun t ht t' ht' h => ?_⟩, ?_⟩
  · change t < 1 at ht
    change t' < 1 at ht'
    obtain rfl : t = 0 := by omega
    obtain rfl : t' = 0 := by omega
    exact absurd (h ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl) (by decide)
  · unfold WellFormed; decide

/-- Malformed: transaction `1` takes no step. -/
example : ¬ WellFormed ((2, [(0, [0], true)]) : StrictSerializabilityInstance) := by
  intro h
  obtain ⟨s, hs, h1⟩ := h.2 1 (by decide)
  simp only [List.mem_singleton] at hs
  subst hs
  exact absurd h1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : strictSerializabilityDec [true] = false := by
  have h : bitDecode (α := StrictSerializabilityInstance) [true] = none := rfl
  simp [strictSerializabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.StrictSerializability
