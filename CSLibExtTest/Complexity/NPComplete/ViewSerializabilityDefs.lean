/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ViewSerializabilityDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ViewSerializability

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Value Schedule MultiversionSerializabilityInstance WellFormed action standard values
    finalValue serial)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MultiversionSerializabilityInstance) :
    viewSerializabilityDec (bitEncode i) = true ↔ WellFormed i ∧ ViewSerializabilityFeasible i := by
  simp [viewSerializabilityDec, bitDecode_bitEncode]

/-- `r₀(x₀) r₁(x₁) w₀(x₁) w₁(x₀)`: each transaction reads what the other one writes. -/
private abbrev crossed : MultiversionSerializabilityInstance :=
  (2, [(0, 0, false), (1, 1, false), (0, 1, true), (1, 0, true)])

/-- `readValues` lists what a transaction reads under the standard interpretation: in `crossed`
both reads see initial values, and in the serial order `0, 1` transaction `1` reads the value
written by transaction `0`. -/
example : readValues crossed.2 1 = [.init 1] ∧
    readValues (serial crossed.2 [0, 1]) 1 = [.app 0 1 [.init 0]] := ⟨rfl, rfl⟩

/-- A single transaction is its own serial schedule. -/
example : viewSerializabilityDec (bitEncode ((1, [(0, 0, false), (0, 0, true)]) :
    MultiversionSerializabilityInstance)) = true := by
  have hs : serial [(0, 0, false), (0, 0, true)] [0] = [(0, 0, false), (0, 0, true)] := by decide
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [0], by decide, fun x => ?_,
    fun t => ?_⟩ <;> simp only [hs]

/-- Every serial order makes one transaction read the other's write, so `crossed` is not view
serializable. -/
private theorem crossed_infeasible : ¬ ViewSerializabilityFeasible crossed := by
  rintro ⟨π, hπ, hfin, -⟩
  let S := crossed.2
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
example : WellFormed crossed ∧ viewSerializabilityDec (bitEncode crossed) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [viewSerializabilityDec, bitDecode_bitEncode, crossed_infeasible]⟩

/-- Reads must agree too: when transaction `1` reads `x₀` after transaction `0` writes it, the
order `1, 0` would make it read the initial value instead. -/
example : readValues [(0, 0, true), (1, 0, false), (1, 1, true)] 1 ≠
    readValues (serial [(0, 0, true), (1, 0, false), (1, 1, true)] [1, 0]) 1 := by
  have e₁ : readValues [(0, 0, true), (1, 0, false), (1, 1, true)] 1 = [.app 0 0 []] := rfl
  have e₂ : readValues (serial [(0, 0, true), (1, 0, false), (1, 1, true)] [1, 0]) 1 =
      [.init 0] := rfl
  rw [e₁, e₂]
  simp

/-- An action of transaction `5` when there is one transaction is malformed, though `serial`
drops it and the final value of `x₀` still comes from transaction `0`. -/
example : ViewSerializabilityFeasible ((1, [(5, 0, true), (0, 0, true)]) :
      MultiversionSerializabilityInstance) ∧
    ¬ WellFormed ((1, [(5, 0, true), (0, 0, true)]) : MultiversionSerializabilityInstance) := by
  have hs : serial [(5, 0, true), (0, 0, true)] [0] = [(0, 0, true)] := by decide
  refine ⟨⟨[0], by decide, fun x => ?_, fun t => ?_⟩, by unfold WellFormed; decide⟩
  · rw [hs]
    rcases x with _ | x
    · rfl
    · rfl
  · rw [hs]
    simp [readValues, MultiversionSerializability.action]
    intro a ha _
    interval_cases a <;> rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : viewSerializabilityDec [true] = false := by
  have h : bitDecode (α := MultiversionSerializabilityInstance) [true] = none := rfl
  simp [viewSerializabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.ViewSerializability
