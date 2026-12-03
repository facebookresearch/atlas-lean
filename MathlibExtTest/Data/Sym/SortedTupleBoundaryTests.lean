/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Sym.SortedTuple
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Symmetric words with ties and an empty alphabet

Sorting the multiset [2,0,2] gives (0,2,2), retaining multiplicity. The empty alphabet has
one empty word and no one-letter word. Primitive multiset counts and the monotone-tuple
counting formula exercise these two boundaries independently.
-/

noncomputable section

namespace SymmetricTupleBoundaryTests

private def word : Sym (Fin 3) 3 :=
  ⟨(↑([2, 0, 2] : List (Fin 3)) : Multiset (Fin 3)), by decide⟩

private def ascending : {f : Fin 3 → Fin 3 // Monotone f} :=
  ⟨![0, 2, 2], by decide⟩

private theorem inverse_word :
    (Sym.sortedTupleEquiv 3).symm ascending = word := by
  apply Subtype.ext
  change (↑(List.ofFn (![0, 2, 2] : Fin 3 → Fin 3)) : Multiset (Fin 3)) =
    ↑([2, 0, 2] : List (Fin 3))
  decide

example : ((Sym.sortedTupleEquiv 3) word).val = ![0, 2, 2] := by
  have h : (Sym.sortedTupleEquiv 3) word = ascending := by
    rw [← inverse_word]
    exact (Sym.sortedTupleEquiv 3).apply_symm_apply ascending
  exact congrArg Subtype.val h

private theorem empty_multiset (s : Multiset (Fin 0)) : s = 0 := by
  refine Multiset.induction_on s rfl ?_
  intro i t _
  exact Fin.elim0 i

example : (Sym.sortedTupleEquiv (α := Fin 0) 0).symm
    (⟨Fin.elim0, by intro i j _; exact Fin.elim0 i⟩ :
      {f : Fin 0 → Fin 0 // Monotone f}) = (⟨0, rfl⟩ : Sym (Fin 0) 0) := by
  apply Subtype.ext
  change (↑(List.ofFn (Fin.elim0 : Fin 0 → Fin 0)) : Multiset (Fin 0)) = 0
  rfl

example : ((Sym.sortedTupleEquiv (α := Fin 0) 0)
    (⟨0, rfl⟩ : Sym (Fin 0) 0)).val = Fin.elim0 := by
  dsimp only [Sym.sortedTupleEquiv]
  funext i
  exact Fin.elim0 i

example : Fintype.card (Sym (Fin 0) 0) = 1 := by
  letI : Unique (Sym (Fin 0) 0) :=
    { default := ⟨0, rfl⟩
      uniq := fun s => Subtype.ext (empty_multiset s.val) }
  exact Fintype.card_unique

example : Fintype.card (Sym (Fin 0) 1) = 0 := by
  letI : IsEmpty (Sym (Fin 0) 1) := ⟨fun s => by
    have h : (0 : ℕ) = 1 := by
      simpa only [empty_multiset s.val, Multiset.card_zero] using s.property
    exact Nat.zero_ne_one h⟩
  exact Fintype.card_eq_zero

example : Fintype.card {f : Fin 0 → Fin 0 // Monotone f} = 1 := by
  rw [Sym.card_monotone_fin 0 0]
  decide

example : Fintype.card {f : Fin 1 → Fin 0 // Monotone f} = 0 := by
  rw [Sym.card_monotone_fin 1 0]
  decide

end SymmetricTupleBoundaryTests
