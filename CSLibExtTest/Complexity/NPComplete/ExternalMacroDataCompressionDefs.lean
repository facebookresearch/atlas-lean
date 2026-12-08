/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ExternalMacroDataCompressionDefs

namespace MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ExternalMacroDataCompressionInstance) :
    externalMacroDataCompressionDec (bitEncode i) = true ↔ WellFormed i ∧ ExternalMacroDataCompressionFeasible i := by
  simp [externalMacroDataCompressionDec, bitDecode_bitEncode]

/-- The string `0` compresses to itself within the bound `1`, whatever the pointer cost. -/
private theorem single_compresses (k c : ℕ) (hk : 0 < k) :
    ExternalMacroDataCompression.Compresses k [0] c 1 :=
  ⟨[], [Sum.inl 0], by simp [ExternalMacroDataCompression.IsOver],
    by simpa [ExternalMacroDataCompression.IsOver] using hk,
    by simp [ExternalMacroDataCompression.pointerCount], fun _ => [], fun _ _ => List.infix_refl _,
    Relation.ReflTransGen.refl⟩

/-- The string `00` has no compression within the bound `1`. With `|C| = 0` nothing is
replaced. With `|C| = 1` the dictionary is empty, so every pointer expands to the empty string
and the length never grows. -/
private theorem double_not_compresses (k c : ℕ) :
    ¬ ExternalMacroDataCompression.Compresses k [0, 0] c 1 := by
  rintro ⟨D, C, hD, hC, hlen, σ, hσ, hreach⟩
  have hDC : D.length + C.length ≤ 1 := le_trans (Nat.le_add_right _ _) hlen
  rcases C with _ | ⟨c0, C⟩
  · rcases Relation.ReflTransGen.cases_head hreach with h | ⟨b, ⟨x, y, p, hx, -⟩, -⟩
    · simp at h
    · simp at hx
  · have hD0 : D = [] := List.eq_nil_of_length_eq_zero (by simp at hDC; omega)
    subst hD0
    have hσ0 : ∀ p < 2, σ p = [] := fun p hp => List.infix_nil.1 (hσ p hp)
    have inv : ∀ v, Relation.ReflTransGen (ExternalMacroDataCompression.ReplaceStep σ)
        (c0 :: C) v → ExternalMacroDataCompression.IsOver k 2 v ∧ v.length ≤ 1 := by
      intro v hv
      induction hv with
      | refl => exact ⟨hC, by simp at hDC ⊢; omega⟩
      | tail _ hst ih =>
        obtain ⟨x, y, p, rfl, rfl⟩ := hst
        have hp : p < 2 := by simpa using ih.1 (Sum.inr p) (by simp)
        rw [hσ0 p hp]
        refine ⟨fun c hc => ih.1 c (by simp at hc ⊢; tauto), ?_⟩
        have := ih.2
        simp at this ⊢
        omega
    have := (inv _ hreach).2
    simp at this

/-- The decision problem accepts the string `0` with pointer cost `1` and bound `1`. -/
example : externalMacroDataCompressionDec
    (bitEncode ((1, [0], 1, 1) : ExternalMacroDataCompressionInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, single_compresses 1 1 (by decide)⟩

/-- It rejects the string `00` with bound `1`, a well-formed instance. -/
example : WellFormed ((1, [0, 0], 1, 1) : ExternalMacroDataCompressionInstance) ∧
    externalMacroDataCompressionDec
      (bitEncode ((1, [0, 0], 1, 1) : ExternalMacroDataCompressionInstance)) = false := by
  have hinf : ¬ ExternalMacroDataCompressionFeasible
      ((1, [0, 0], 1, 1) : ExternalMacroDataCompressionInstance) := double_not_compresses 1 1
  exact ⟨by unfold WellFormed; decide, by
    simp [externalMacroDataCompressionDec, bitDecode_bitEncode, hinf]⟩

/-- It rejects pointer cost `0`: the string `0` still compresses to itself, and only the
requirement `0 < h` rejects it. -/
example : ExternalMacroDataCompressionFeasible
      ((1, [0], 0, 1) : ExternalMacroDataCompressionInstance) ∧
    externalMacroDataCompressionDec
      (bitEncode ((1, [0], 0, 1) : ExternalMacroDataCompressionInstance)) = false := by
  have hw : ¬ WellFormed ((1, [0], 0, 1) : ExternalMacroDataCompressionInstance) := by
    unfold WellFormed; decide
  exact ⟨single_compresses 1 0 (by decide), by
    simp [externalMacroDataCompressionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a letter outside the alphabet. -/
example : ¬ WellFormed ((1, [1], 1, 1) : ExternalMacroDataCompressionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : externalMacroDataCompressionDec [true] = false := by
  have h : bitDecode (α := ExternalMacroDataCompressionInstance) [true] = none := rfl
  simp [externalMacroDataCompressionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression
