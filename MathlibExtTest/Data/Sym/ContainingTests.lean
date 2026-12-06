/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Sym.Containing
import Mathlib.Tactic.FinCases

/-!
# Symmetric words containing two equal letters

The size-three words on `Fin 3` containing `{0,0}` are precisely `{0,0,i}` for `i : Fin 3`.
Removing the two zeros leaves `{i}`, and adding them reconstructs the original word.
Size one gives zero words. A one-letter alphabet also exercises the counting formula when
the fixed multiset is larger than the alphabet.
-/

noncomputable section

namespace SymContainingTests

private def repeated : Multiset (Fin 3) := ↑([0, 0] : List (Fin 3))

private def extension (i : Fin 3) : Sym (Fin 3) 3 :=
  ⟨↑([0, 0, i] : List (Fin 3)), rfl⟩

private theorem extension_contains (i : Fin 3) : repeated ≤ (extension i).val := by
  fin_cases i <;> decide

private def containing (i : Fin 3) : {s : Sym (Fin 3) 3 // repeated ≤ s.val} :=
  ⟨extension i, extension_contains i⟩

example (s : Sym (Fin 3) 3) : repeated ≤ s.val ↔ ∃ i : Fin 3, s = extension i := by
  constructor
  · intro hs
    have hc : (s.val - repeated).card = 1 := by
      rw [Multiset.card_sub hs, s.property]
      decide
    obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hc
    refine ⟨i, ?_⟩
    apply Subtype.ext
    have h := Multiset.sub_add_cancel hs
    rw [hi] at h
    calc
      s.val = {i} + repeated := h.symm
      _ = (extension i).val := by fin_cases i <;> decide
  · rintro ⟨i, rfl⟩
    exact extension_contains i

example (i : Fin 3) : ((Sym.containingFixedEquiv repeated 1) (containing i)).val = {i} := by
  have h : (extension i).val = {i} + repeated := by
    fin_cases i <;> decide
  let : DecidableEq (Fin 3) := Classical.decEq _
  change (extension i).val - repeated = {i}
  rw [h, Multiset.add_sub_cancel_right]

example (i : Fin 3) : (Sym.containingFixedEquiv repeated 1).symm
    (⟨{i}, rfl⟩ : Sym (Fin 3) 1) = containing i := by
  apply Subtype.ext
  apply Subtype.ext
  change ({i} : Multiset (Fin 3)) + repeated = (extension i).val
  fin_cases i <;> decide

example : Fintype.card {s : Sym (Fin 3) 3 // repeated ≤ s.val} = 3 := by
  rw [Sym.card_containing_fixed_fin_of_card_le 2 3 repeated (by decide)]
  decide

example (s : Sym (Fin 3) 1) : ¬ repeated ≤ s.val := by
  intro hs
  have h := Multiset.card_le_card hs
  change 2 ≤ s.val.card at h
  rw [s.property] at h
  omega

example : Fintype.card {s : Sym (Fin 3) 1 // repeated ≤ s.val} = 0 := by
  exact Sym.card_containing_fixed_fin_eq_zero 2 1 repeated (by decide)

example : Fintype.card {s : Sym (Fin 1) 3 //
    (↑([0, 0] : List (Fin 1)) : Multiset (Fin 1)) ≤ s.val} = 1 := by
  rw [Sym.card_containing_fixed_fin_of_card_le 0 3
    (↑([0, 0] : List (Fin 1))) (by decide)]
  decide

example : Fintype.card {s : Sym (Fin 1) 1 //
    (↑([0, 0] : List (Fin 1)) : Multiset (Fin 1)) ≤ s.val} = 0 := by
  exact Sym.card_containing_fixed_fin_eq_zero 0 1
    (↑([0, 0] : List (Fin 1))) (by decide)

end SymContainingTests
