/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OredangoDefs

namespace MetaMathlibExt.Complexity.NPComplete.Oredango

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OredangoInstance) :
    oredangoDec (bitEncode i) = true ↔ WellFormed i ∧ OredangoFeasible i := by
  simp [oredangoDec, bitDecode_bitEncode]

/-- In a grid holding only the circles of one cell, no three circles are consecutive. -/
private theorem no_triple (i : OredangoInstance) (h : ∀ c ∈ circles i, c = (0, 0)) :
    (∀ a b c, ¬ RowConsecutive i a b c) ∧ ∀ a b c, ¬ ColumnConsecutive i a b c := by
  refine ⟨fun a b c hr => ?_, fun a b c hr => ?_⟩
  · obtain ⟨ha, hb, -, -, -, hab, -⟩ := hr
    rw [h a ha, h b hb] at hab
    exact lt_irrefl _ hab
  · obtain ⟨ha, hb, -, -, -, hab, -⟩ := hr
    rw [h a ha, h b hb] at hab
    exact lt_irrefl _ hab

/-- The one circle of a skewer without a number may be colored either way. -/
private theorem one_feasible :
    OredangoFeasible ((1, 1, [([(0, 0)], false, 0)]) : OredangoInstance) := by
  have ht := no_triple ((1, 1, [([(0, 0)], false, 0)]) : OredangoInstance)
    (fun c hc => by simpa [circles] using hc)
  refine ⟨fun _ => true, fun s hs h => ?_, fun s hs k hk => ?_,
    fun a b c h => absurd h (ht.1 a b c), fun a b c h => absurd h (ht.2 a b c)⟩
  · simp at hs
    subst hs
    simp at h
  · simp at hs
    subst hs
    simp at hk

/-- A skewer of one circle cannot have two black circles. -/
private theorem two_not_feasible :
    ¬ OredangoFeasible ((1, 1, [([(0, 0)], true, 2)]) : OredangoInstance) := by
  rintro ⟨black, ha, -⟩
  have h := ha ([(0, 0)], true, 2) (by simp) rfl
  have hle := List.length_filter_le black [(0, 0)]
  simp only at h
  rw [h] at hle
  simp at hle

/-- A one-cell grid with a skewer of one circle is well formed. -/
private theorem one_wellFormed (b : Bool) (k : ℕ) :
    WellFormed ((1, 1, [([(0, 0)], b, k)]) : OredangoInstance) :=
  ⟨Nat.one_pos, Nat.one_pos, fun s hs => by simp at hs; subst hs; exact ⟨by simp, by simp⟩,
    fun c hc => by simp [circles] at hc; subst hc; exact ⟨Nat.one_pos, Nat.one_pos⟩,
    by simp [circles]⟩

/-- The decision problem accepts the one-circle skewer without a number. -/
example : oredangoDec (bitEncode ((1, 1, [([(0, 0)], false, 0)]) : OredangoInstance)) = true :=
  (dec_bitEncode _).2 ⟨one_wellFormed _ _, one_feasible⟩

/-- It rejects the one-circle skewer numbered `2`, a well-formed instance. -/
example : WellFormed ((1, 1, [([(0, 0)], true, 2)]) : OredangoInstance) ∧
    oredangoDec (bitEncode ((1, 1, [([(0, 0)], true, 2)]) : OredangoInstance)) = false :=
  ⟨one_wellFormed _ _, by simp [oredangoDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a circle outside the grid: one circle never meets the rules, and only the in-grid
check rejects it. -/
example : OredangoFeasible ((1, 1, [([(5, 5)], false, 0)]) : OredangoInstance) ∧
    oredangoDec (bitEncode ((1, 1, [([(5, 5)], false, 0)]) : OredangoInstance)) = false := by
  have hw : ¬ WellFormed ((1, 1, [([(5, 5)], false, 0)]) : OredangoInstance) := fun h =>
    absurd (h.2.2.2.1 (5, 5) (by simp [circles])).1 (by decide)
  have hrow : ∀ a b c,
      ¬ RowConsecutive ((1, 1, [([(5, 5)], false, 0)]) : OredangoInstance) a b c :=
    fun a b c hr => by
      obtain ⟨ha, hb, -, -, -, hab, -⟩ := hr
      simp [circles] at ha hb
      subst ha hb
      exact lt_irrefl _ hab
  have hcol : ∀ a b c,
      ¬ ColumnConsecutive ((1, 1, [([(5, 5)], false, 0)]) : OredangoInstance) a b c :=
    fun a b c hr => by
      obtain ⟨ha, hb, -, -, -, hab, -⟩ := hr
      simp [circles] at ha hb
      subst ha hb
      exact lt_irrefl _ hab
  refine ⟨⟨fun _ => true, fun s hs h => ?_, fun s hs k hk => ?_,
    fun a b c h => absurd h (hrow a b c), fun a b c h => absurd h (hcol a b c)⟩, by
    simp [oredangoDec, bitDecode_bitEncode, hw]⟩
  · simp at hs
    subst hs
    simp at h
  · simp at hs
    subst hs
    simp at hk

/-- A lone continuation bit is a truncated instance encoding. -/
example : oredangoDec [true] = false := by
  have h : bitDecode (α := OredangoInstance) [true] = none := rfl
  simp [oredangoDec, h]

end MetaMathlibExt.Complexity.NPComplete.Oredango
