/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NQueensCompletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NQueensCompletionInstance) :
    nQueensCompletionDec (bitEncode i) = true ↔ WellFormed i ∧ NQueensCompletionFeasible i := by
  simp [nQueensCompletionDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := NQueensCompletionInstance

/-- Queens attack along rows, columns and both diagonals, but not a knight's move away; a queen
does not attack itself. -/
example : Attacks (0, 0) (1, 1) ∧ Attacks (1, 0) (0, 1) ∧ ¬ Attacks (0, 0) (1, 2) ∧
    ¬ Attacks (0, 0) (0, 0) := by
  unfold Attacks; decide

/-- Well-formedness, checked clause by clause. -/
private theorem wf_of (i : Inst) (h1 : 1 ≤ size i) (h2 : ∀ row ∈ i, row.length = size i)
    (h3 : ∀ β < size i, ∀ α < size i, ∀ α' < size i,
      (i.getD β []).getD α false = true → (i.getD β []).getD α' false = true → α = α')
    (h4 : ∀ α < size i, ∀ β < size i, ∀ β' < size i,
      (i.getD β []).getD α false = true → (i.getD β' []).getD α false = true → β = β') :
    WellFormed i := ⟨h1, h2, h3, h4⟩

/-- A board of size `1` with its queen placed. -/
private abbrev yes : NQueensCompletionInstance := [[true]]

/-- An empty board of size `2`. -/
private abbrev no : NQueensCompletionInstance := [[false, false], [false, false]]

/-- The one queen solves the `1`-queens problem. -/
private theorem one_solution (i : Inst) (h : size i = 1) : NQueensCompletionFeasible i := by
  refine ⟨{(0, 0)}, fun q hq => ?_, by simp [h], fun q hq q' hq' ha => ?_, fun α hα β hβ _ => ?_⟩
  · simp only [Finset.mem_singleton] at hq
    subst hq
    simp [h]
  · simp only [Finset.mem_singleton] at hq hq'
    subst hq hq'
    exact ha.1 rfl
  · obtain rfl : α = 0 := by omega
    obtain rfl : β = 0 := by omega
    simp

/-- The decision problem accepts `yes`. -/
example : nQueensCompletionDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨wf_of _ (by decide) (by decide) (by decide) (by decide),
    one_solution _ rfl⟩

/-- Any two squares of a `2 × 2` board attack each other. -/
private theorem attacks_two (a b : ℕ × ℕ) (ha1 : a.1 < 2) (ha2 : a.2 < 2) (hb1 : b.1 < 2)
    (hb2 : b.2 < 2) (hab : a ≠ b) : Attacks a b := by
  refine ⟨hab, ?_⟩
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at ha1 ha2 hb1 hb2 ⊢
  simp only [ne_eq, Prod.mk.injEq] at hab
  omega

/-- Two queens on a `2 × 2` board always attack each other. -/
private theorem no_infeasible : ¬ NQueensCompletionFeasible no := by
  rintro ⟨S, hin, hcard, hna, -⟩
  have h2 : S.card = 2 := hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
  obtain ⟨ha1, ha2⟩ := hin a ha
  obtain ⟨hb1, hb2⟩ := hin b hb
  exact hna a ha b hb (attacks_two a b ha1 ha2 hb1 hb2 hab)

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ nQueensCompletionDec (bitEncode no) = false :=
  ⟨wf_of _ (by decide) (by decide) (by decide) (by decide),
    by simp [nQueensCompletionDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A row longer than the board is malformed; only the first column is read, so the one queen
still completes it. -/
example : NQueensCompletionFeasible ([[false, true]] : Inst) ∧
    nQueensCompletionDec (bitEncode ([[false, true]] : Inst)) = false := by
  have hw : ¬ WellFormed ([[false, true]] : Inst) := fun h =>
    absurd (h.2.1 [false, true] (by simp)) (by decide)
  exact ⟨one_solution _ rfl, by simp [nQueensCompletionDec, bitDecode_bitEncode, hw]⟩

/-- Missing entries read as empty squares. -/
example : ¬ Placed [[true], []] (0, 1) := by unfold Placed; decide

/-- Two queens in one row are malformed, and the empty board is malformed. -/
example : ¬ WellFormed ([[true, true], [false, false]] : Inst) ∧ ¬ WellFormed ([] : Inst) :=
  ⟨fun h => absurd (h.2.2.1 0 (by decide) 0 (by decide) 1 (by decide) rfl rfl) (by decide),
    fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : nQueensCompletionDec [true] = false := by
  have h : bitDecode (α := NQueensCompletionInstance) [true] = none := rfl
  simp [nQueensCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.NQueensCompletion
