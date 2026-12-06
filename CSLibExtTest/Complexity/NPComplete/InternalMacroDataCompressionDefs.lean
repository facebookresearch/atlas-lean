/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ExternalMacroDataCompression (ExternalMacroDataCompressionInstance MacroSymbol IsOver
  pointerCount ReplaceStep WellFormed)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ExternalMacroDataCompressionInstance) :
    internalMacroDataCompressionDec (bitEncode i) = true ↔
      WellFormed i ∧ InternalMacroDataCompressionFeasible i := by
  simp [internalMacroDataCompressionDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := ExternalMacroDataCompressionInstance

/-- When `C` has at most one symbol, replacing a pointer by a substring of `C` never lengthens a
word and only introduces pointers of `C`: every word reached from `C` has at most one symbol. -/
private theorem reach_length {k m : ℕ} {σ : ℕ → List MacroSymbol} {C : List MacroSymbol}
    (hC : IsOver k m C) (h1 : C.length ≤ 1) (hσ : ∀ p < m, σ p <:+: C) {v : List MacroSymbol}
    (h : Relation.ReflTransGen (ReplaceStep σ) C v) :
    v.length ≤ 1 ∧ ∀ c ∈ v, Sum.elim (fun _ => True) (· < m) c := by
  induction h with
  | refl => exact ⟨h1, fun c hc => by have := hC c hc; cases c <;> simp_all⟩
  | tail _ hstep ih =>
    obtain ⟨x, y, p, rfl, rfl⟩ := hstep
    obtain ⟨hlen, hall⟩ := ih
    have hp : p < m := by simpa using hall (Sum.inr p) (by simp)
    have hinf := hσ p hp
    refine ⟨?_, fun c hc => ?_⟩
    · have := hinf.length_le
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    · simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact hall c (by simp [hc])
      · have := hC c (hinf.subset hc)
        cases c <;> simp_all
      · exact hall c (by simp [hc])

/-- The string `0000` over `{0}` with pointer cost `1` and bound `3`. -/
private abbrev yes : ExternalMacroDataCompressionInstance := (1, [0, 0, 0, 0], 1, 3)

/-- The string `00` over `{0}` with pointer cost `1` and bound `1`. -/
private abbrev no : ExternalMacroDataCompressionInstance := (1, [0, 0], 1, 1)

/-- `C = 0 0 p₀` with `p₀` pointing at its prefix `0 0`: one replacement gives `0000`, at cost
`3`. -/
private theorem yes_feasible : InternalMacroDataCompressionFeasible yes := by
  refine ⟨[.inl 0, .inl 0, .inr 0], by intro c hc; fin_cases hc <;> simp, by decide,
    fun _ => [.inl 0, .inl 0], fun _ _ => ⟨[], [.inr 0], rfl⟩, ?_⟩
  exact Relation.ReflTransGen.single ⟨[.inl 0, .inl 0], [], 0, rfl, rfl⟩

/-- The decision problem accepts `yes`. -/
example : internalMacroDataCompressionDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- A word of length `1` cannot grow into `00`, since replacement never lengthens it. -/
private theorem no_infeasible : ¬ InternalMacroDataCompressionFeasible no := by
  rintro ⟨C, hC, hcost, σ, hσ, hreach⟩
  change C.length + 0 * pointerCount C ≤ 1 at hcost
  have := (reach_length hC (by omega) hσ hreach).1
  simp at this

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ internalMacroDataCompressionDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [internalMacroDataCompressionDec, bitDecode_bitEncode, no_infeasible]⟩

/-- The word `0 0 p₀`. -/
private abbrev oop : List MacroSymbol := [.inl 0, .inl 0, .inr 0]

/-- Pointers count once in the length and `h - 1` more times: `0 0 p₀` costs `3` with `h = 1`
and `4` with `h = 2`. -/
example : oop.length + (1 - 1) * pointerCount oop = 3 ∧
    oop.length + (2 - 1) * pointerCount oop = 4 := by decide

/-- The pointer cost `0` is malformed; `h - 1` truncates to `0`, so the uncompressed string meets
the bound and the instance is feasible. -/
example : InternalMacroDataCompressionFeasible ((1, [0], 0, 1) : Inst) ∧
    internalMacroDataCompressionDec (bitEncode ((1, [0], 0, 1) : Inst)) = false := by
  have hw : ¬ WellFormed ((1, [0], 0, 1) : Inst) := by unfold WellFormed; decide
  exact ⟨⟨[.inl 0], by intro c hc; fin_cases hc; simp, by decide, fun _ => [],
    fun _ _ => List.nil_infix, Relation.ReflTransGen.refl⟩,
      by simp [internalMacroDataCompressionDec, bitDecode_bitEncode, hw]⟩

/-- A letter outside the alphabet, or the bound `0`, is malformed. -/
example : ¬ WellFormed ((1, [1], 1, 1) : Inst) ∧ ¬ WellFormed ((1, [0], 1, 0) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : internalMacroDataCompressionDec [true] = false := by
  have h : bitDecode (α := ExternalMacroDataCompressionInstance) [true] = none := rfl
  simp [internalMacroDataCompressionDec, h]

end MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression
