/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CircularOnesMatrixAugmentationDefs
import Mathlib.Data.Fintype.Perm

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConsecutiveOnesMatrixAugmentationInstance) :
    circularOnesMatrixAugmentationDec (bitEncode i) = true ↔
      ConsecutiveOnesMatrixAugmentation.WellFormed i ∧
        CircularOnesMatrixAugmentationFeasible i := by
  simp [circularOnesMatrixAugmentationDec, bitDecode_bitEncode]

/-- The row with `1`'s in columns `0, 1`. -/
private abbrev p₀ : List Bool := [true, true, false, false]

/-- The row with `1`'s in columns `1, 2`. -/
private abbrev p₁ : List Bool := [false, true, true, false]

/-- The row with `1`'s in columns `0, 2`. -/
private abbrev p₂ : List Bool := [true, false, true, false]

/-- Each of the rows `p₀`, `p₁`, `p₂` twice, on four columns; bound `K`. -/
private abbrev dup (K : ℕ) : ConsecutiveOnesMatrixAugmentationInstance :=
  (4, [p₀, p₀, p₁, p₁, p₂, p₂], K)

set_option synthInstance.maxSize 4096 in
/-- The three rows split the four columns into pairs in the three possible ways, and every order
of four columns separates one of these splittings, so no order gives all three rows circular
ones. -/
private theorem no_common_order : ∀ σ : Equiv.Perm (Fin 4), ¬
    ((CircularOnesSubmatrix.EntriesConsecutive p₀ σ true ∨
        CircularOnesSubmatrix.EntriesConsecutive p₀ σ false) ∧
      (CircularOnesSubmatrix.EntriesConsecutive p₁ σ true ∨
        CircularOnesSubmatrix.EntriesConsecutive p₁ σ false) ∧
      (CircularOnesSubmatrix.EntriesConsecutive p₂ σ true ∨
        CircularOnesSubmatrix.EntriesConsecutive p₂ σ false)) := by
  unfold CircularOnesSubmatrix.EntriesConsecutive
  decide +kernel

/-- With one change, one of the two copies of every row is unchanged, so the unchanged copies
would need a common order: bound `1` fails. -/
private theorem dup_one_infeasible : ¬ CircularOnesMatrixAugmentationFeasible (dup 1) := by
  rintro ⟨B, hmono, hcard, σ, hσ⟩
  have unch : ∀ r r' : Fin 6, r ≠ r' →
      (∀ c, B r c = entry (dup 1) r c) ∨ (∀ c, B r' c = entry (dup 1) r' c) := by
    intro r r' hne
    by_contra h
    simp only [not_or, not_forall] at h
    obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := h
    have mem : ∀ r c, B r c ≠ entry (dup 1) r c → (r, c) ∈ (Finset.univ.filter fun
        p : Fin (dup 1).2.1.length × Fin (dup 1).1 =>
          entry (dup 1) p.1 p.2 = false ∧ B p.1 p.2 = true) := by
      intro r c h
      have hm := hmono r c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases he : entry (dup 1) r c <;> cases hb : B r c <;> simp_all
    have := Finset.card_le_one.1 hcard _ (mem r c hc) _ (mem r' c' hc')
    exact hne (congrArg Prod.fst this)
  have row : ∀ r : Fin 6, (∀ c, B r c = entry (dup 1) r c) →
      CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (entry (dup 1) r)) σ true ∨
        CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (entry (dup 1) r)) σ false :=
    fun r h => by simpa only [show B r = entry (dup 1) r from funext h] using hσ r
  have e₀ : ∀ r : Fin 6, r = 0 ∨ r = 1 → List.ofFn (entry (dup 1) r) = p₀ := by decide
  have e₁ : ∀ r : Fin 6, r = 2 ∨ r = 3 → List.ofFn (entry (dup 1) r) = p₁ := by decide
  have e₂ : ∀ r : Fin 6, r = 4 ∨ r = 5 → List.ofFn (entry (dup 1) r) = p₂ := by decide
  apply no_common_order σ
  refine ⟨?_, ?_, ?_⟩
  · rcases unch 0 1 (by decide) with h | h
    · simpa only [e₀ 0 (by decide)] using row 0 h
    · simpa only [e₀ 1 (by decide)] using row 1 h
  · rcases unch 2 3 (by decide) with h | h
    · simpa only [e₁ 2 (by decide)] using row 2 h
    · simpa only [e₁ 3 (by decide)] using row 3 h
  · rcases unch 4 5 (by decide) with h | h
    · simpa only [e₂ 4 (by decide)] using row 4 h
    · simpa only [e₂ 5 (by decide)] using row 5 h

/-- Two changes suffice: setting column `1` of both copies of `p₂` gives `[1, 1, 1, 0]`, and then
the given column order has circular ones in every row. -/
private theorem dup_two_feasible : CircularOnesMatrixAugmentationFeasible (dup 2) := by
  refine ⟨fun r c => entry (dup 2) r c || (4 ≤ (r : ℕ) && (c : ℕ) = 1), ?_, by decide,
    Equiv.refl _, ?_⟩
  · intro r c h
    simp [h]
  · unfold CircularOnesSubmatrix.EntriesConsecutive
    decide

/-- The decision problem accepts the encoding of `dup 2`. -/
example : circularOnesMatrixAugmentationDec (bitEncode (dup 2)) = true := by
  have hw : WellFormed (dup 2) := by unfold WellFormed; decide
  simp [circularOnesMatrixAugmentationDec, bitDecode_bitEncode, hw, dup_two_feasible]

/-- It rejects the encoding of the well-formed instance `dup 1`. -/
example : WellFormed (dup 1) ∧ circularOnesMatrixAugmentationDec (bitEncode (dup 1)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [circularOnesMatrixAugmentationDec, bitDecode_bitEncode, dup_one_infeasible]⟩

/-- Circular, not consecutive: the `1`'s of `[1, 0, 0, 1]` are not consecutive in the given
order, but its `0`'s are, so the row has circular ones. -/
example : ¬ CircularOnesSubmatrix.EntriesConsecutive [true, false, false, true]
      (Equiv.refl (Fin 4)) true ∧
    CircularOnesSubmatrix.EntriesConsecutive [true, false, false, true]
      (Equiv.refl (Fin 4)) false := by
  unfold CircularOnesSubmatrix.EntriesConsecutive
  decide

/-- Malformed: a row `[1]` for four columns. Entries past the row read as `0`, so the matrix
already has circular ones and the feasibility predicate alone accepts it; `WellFormed` rejects
it. -/
example : CircularOnesMatrixAugmentationFeasible
      ((4, [[true]], 1) : ConsecutiveOnesMatrixAugmentationInstance) ∧
    circularOnesMatrixAugmentationDec
      (bitEncode ((4, [[true]], 1) : ConsecutiveOnesMatrixAugmentationInstance)) = false := by
  have hw : ¬ WellFormed ((4, [[true]], 1) : ConsecutiveOnesMatrixAugmentationInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨entry _, fun _ _ h => h, by decide, Equiv.refl _, ?_⟩, by
    simp [circularOnesMatrixAugmentationDec, bitDecode_bitEncode, hw]⟩
  unfold CircularOnesSubmatrix.EntriesConsecutive
  decide

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed (dup 0) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : circularOnesMatrixAugmentationDec [true] = false := by
  have h : bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) [true] = none := rfl
  simp [circularOnesMatrixAugmentationDec, h]

end MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation
