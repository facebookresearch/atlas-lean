/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCostDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (h : ℕ) (i : InternalMacroDataCompressionFixedPointerCostInstance) :
    internalMacroDataCompressionFixedPointerCostDec h (bitEncode i) = true ↔
      ExternalMacroDataCompression.WellFormed (withCost h i) ∧
        InternalMacroDataCompression.InternalMacroDataCompressionFeasible (withCost h i) := by
  simp [internalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := InternalMacroDataCompressionFixedPointerCostInstance

open ExternalMacroDataCompression (MacroSymbol IsOver pointerCount ReplaceStep WellFormed)
open InternalMacroDataCompression (InternalMacroDataCompressionFeasible)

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

/-- The string `0000` over `{0}` with bound `3`. -/
private abbrev yes : InternalMacroDataCompressionFixedPointerCostInstance := (1, [0, 0, 0, 0], 3)

/-- The string `00` over `{0}` with bound `1`. -/
private abbrev no : InternalMacroDataCompressionFixedPointerCostInstance := (1, [0, 0], 1)

/-- With pointer cost `1`, `C = 0 0 p₀` with `p₀` pointing at `0 0` costs `3`. -/
private theorem yes_feasible : InternalMacroDataCompressionFeasible (withCost 1 yes) := by
  refine ⟨[.inl 0, .inl 0, .inr 0], by intro c hc; fin_cases hc <;> simp, by decide,
    fun _ => [.inl 0, .inl 0], fun _ _ => ⟨[], [.inr 0], rfl⟩, ?_⟩
  exact Relation.ReflTransGen.single ⟨[.inl 0, .inl 0], [], 0, rfl, rfl⟩

/-- The decision problem for pointer cost `1` accepts `yes`. -/
example : internalMacroDataCompressionFixedPointerCostDec 1 (bitEncode yes) = true :=
  (dec_bitEncode _ _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- A word of length `1` cannot grow into `00`, whatever the pointer cost. -/
private theorem no_infeasible (h : ℕ) : ¬ InternalMacroDataCompressionFeasible (withCost h no) := by
  rintro ⟨C, hC, hcost, σ, hσ, hreach⟩
  change C.length + (h - 1) * pointerCount C ≤ 1 at hcost
  have := (reach_length hC (by omega) hσ hreach).1
  simp at this

/-- It rejects the well-formed instance `no` for pointer cost `1`. -/
example : WellFormed (withCost 1 no) ∧
    internalMacroDataCompressionFixedPointerCostDec 1 (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [internalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode, no_infeasible]⟩

/-- The pointer cost is fixed by the problem: for `h = 0` every instance is malformed, so `yes` is
rejected. -/
example : internalMacroDataCompressionFixedPointerCostDec 0 (bitEncode yes) = false := by
  have hw : ¬ WellFormed (withCost 0 yes) := by unfold WellFormed; decide
  simp [internalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode, hw]

/-- The instance carries no pointer cost of its own: `withCost` inserts the fixed `h`. -/
example : withCost 7 yes = (1, [0, 0, 0, 0], 7, 3) := rfl

/-- The bound `0` is malformed; the empty string is its own compression at cost `0`, so the
instance is feasible. -/
example : InternalMacroDataCompressionFeasible (withCost 1 ((1, [], 0) : Inst)) ∧
    internalMacroDataCompressionFixedPointerCostDec 1 (bitEncode ((1, [], 0) : Inst)) = false := by
  have hw : ¬ WellFormed (withCost 1 ((1, [], 0) : Inst)) := by unfold WellFormed; decide
  exact ⟨⟨[], fun _ h => by simp at h, by decide, fun _ => [], fun _ _ => List.nil_infix,
    Relation.ReflTransGen.refl⟩,
      by simp [internalMacroDataCompressionFixedPointerCostDec, bitDecode_bitEncode, hw]⟩

/-- A letter outside the alphabet is malformed. -/
example : ¬ WellFormed (withCost 1 ((1, [1], 1) : Inst)) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (h : ℕ) : internalMacroDataCompressionFixedPointerCostDec h [true] = false := by
  have h : bitDecode (α := InternalMacroDataCompressionFixedPointerCostInstance) [true] = none :=
    rfl
  simp [internalMacroDataCompressionFixedPointerCostDec, h]

end MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
