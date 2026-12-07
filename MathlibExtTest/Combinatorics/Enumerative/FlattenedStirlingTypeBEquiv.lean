/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingTypeBBijection

open MetaMathlibExt

-- At n = 1 the partition with sole block {-1, 0, 1} maps to the word 1221.
example : ∃ P : Finpartition (Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)),
    IsTypeBSetPartition P ∧ List.ofFn (typeBFlattenedWord P) = [1, 2, 2, 1] := by
  let P : Finpartition (Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)) :=
    Finpartition.indiscrete (by decide)
  have hP : IsTypeBSetPartition P := isTypeBSetPartition_indiscrete 1
  have hpart {i : ℤ} (hi : i ∈ Finset.Icc (-1 : ℤ) 1) :
      P.part i = Finset.Icc (-1 : ℤ) 1 :=
    P.part_eq_of_mem (by simp only [P, Finpartition.indiscrete_parts, Finset.mem_singleton,
      Nat.cast_one]) hi
  have hlabels : adlerBlockLabels P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi, h⟩ := mem_adlerBlockLabels.mp hi
    have ei : i = 1 := by simpa using hi
    subst i
    rw [hpart (by decide)] at h
    exact (by decide : ¬ (1 : ℤ) < -(-1 : ℤ)) ((h (-1) (by decide)).2 (by decide))
  have hz : typeBShift ((P.part 0).filter (0 ≤ ·)) = {1, 2} := by
    rw [hpart (by decide), show (Finset.Icc (-1 : ℤ) 1).filter (0 ≤ ·) = {0, 1} by decide]
    ext a
    simp only [mem_typeBShift, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl, rfl⟩ <;> decide
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr rfl, rfl⟩
  have hs : ({1, 2} : Finset ℕ).sort (· ≤ ·) = [1, 2] := by
    apply (Finset.sortedLT_sort _).eq_of_mem_iff (by decide)
    simp
  have hword : typeBFlattenedWordList P = [1, 2, 2, 1] := by
    apply List.reverse_injective
    rw [reverse_typeBFlattenedWordList, hlabels, hz, wrappedWord_eq_of_sort_eq hs]
    simp only [Finset.sort_empty, List.reverse_nil, List.flatMap_nil, List.nil_append]
    decide
  exact ⟨P, hP, (ofFn_typeBFlattenedWord_of_length_eq P (by rw [hword]; decide)).trans hword⟩

example : Nonempty ({w : Fin 4 → ℕ // IsStirlingPermutation 2 w ∧ IsFlattenedWord w} ≃
    {P : Finpartition (Finset.Icc (-1 : ℤ) 1) // IsTypeBSetPartition P}) :=
  nonempty_flattenedStirling_equiv_typeBSetPartition 1 le_rfl
