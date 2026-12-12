/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EquivalenceDeletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : EquivalenceDeletionInstance) :
    equivalenceDeletionDec (bitEncode i) = true ↔
      WellFormed i ∧ EquivalenceDeletionFeasible i := by
  simp [equivalenceDeletionDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : EquivalenceDeletionInstance)
    (h : ¬ WellFormed i) : equivalenceDeletionDec (bitEncode i) = false := by
  simp [equivalenceDeletionDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : equivalenceDeletionDec [true] = false := by
  have h : bitDecode (α := EquivalenceDeletionInstance) [true] = none := rfl
  simp [equivalenceDeletionDec, h]

open Cslib.Logic.LegacyPL

/-- `x₀ ≡ x₀` holds and `x₀ ≡ ¬x₀` fails under every assignment. -/
example : EquivSatisfied (fun _ => true) ((0, true), (0, true)) := by
  unfold EquivSatisfied CNFLiteral.Satisfies; decide

example (a : ℕ → Bool) : ¬ EquivSatisfied a ((0, true), (0, false)) := by
  unfold EquivSatisfied CNFLiteral.Satisfies
  cases a 0 <;> simp

/-- Deleting the one unsatisfiable equivalence `x₀ ≡ ¬x₀` stays within `K = 1`. -/
example : equivalenceDeletionDec (bitEncode (1, [((0, true), (0, false))], 1)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true], rfl, [], List.nil_sublist _,
    by decide, by simp⟩

/-- A bound `K = 0` is malformed, so the instance is rejected. -/
example : equivalenceDeletionDec (bitEncode (1, [((0, true), (0, false))], 0)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion
