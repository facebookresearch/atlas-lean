/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FastVanDerWaerdenGame
import Mathlib.Tactic.NormNum

open MetaMathlibExt.FastVanDerWaerdenGame

-- Check both the exact type and the named arguments on the direct import.
example (S : Finset ℚ) (hS : 4 ≤ S.card) (i j i' j' : Fin S.card)
    (h : IsSymmetricOfType S i j) (h' : IsSymmetricOfType S i' j') : i = i' ∧ j = j' :=
  isSymmetricOfType_unique (S := S) (hS := hS) (i := i) (j := j) (i' := i') (j' := j')
    (h := h) (h' := h')

private def four : Finset ℚ := ([0, 1, 2, 4] : List ℚ).toFinset

private theorem four_sort : four.sort = [0, 1, 2, 4] :=
  (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)

-- At the cardinality bound, the type (1, 3) occurs and is unique.
example (i j : Fin four.card) (h : IsSymmetricOfType four i j) :
    i = ⟨1, by decide⟩ ∧ j = ⟨3, by decide⟩ := by
  have hs : IsSymmetricOfType four ⟨1, by decide⟩ ⟨3, by decide⟩ := by
    refine ⟨by decide, 2, 0, by decide, ?_⟩
    simp only [Finset.orderEmbOfFin_apply, four_sort, Fin.getElem_fin]
    decide +kernel
  exact isSymmetricOfType_unique four (by decide) i j _ _ h hs

private def reflected : Finset ℚ := ([0, 2, 3, 4] : List ℚ).toFinset

private theorem reflected_sort : reflected.sort = [0, 2, 3, 4] :=
  (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)

-- Its reflection is instead of type (0, 2), with zero-based indices.
example (i j : Fin reflected.card) (h : IsSymmetricOfType reflected i j) :
    i = ⟨0, by decide⟩ ∧ j = ⟨2, by decide⟩ := by
  have hs : IsSymmetricOfType reflected ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    refine ⟨by decide, 1 / 2, 2, by norm_num, ?_⟩
    simp only [Finset.orderEmbOfFin_apply, reflected_sort, Fin.getElem_fin]
    decide +kernel
  exact isSymmetricOfType_unique reflected (by decide) i j _ _ h hs

private def progression : Finset ℚ := ([0, 1, 2, 3, 4] : List ℚ).toFinset

private theorem progression_sort : progression.sort = [0, 1, 2, 3, 4] :=
  (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)

example (i j : Fin progression.card) (h : IsSymmetricOfType progression i j) :
    i = ⟨0, by decide⟩ ∧ j = ⟨4, by decide⟩ := by
  have hs : IsSymmetricOfType progression ⟨0, by decide⟩ ⟨4, by decide⟩ := by
    refine ⟨by decide, 1, 1, by decide, ?_⟩
    simp only [Finset.orderEmbOfFin_apply, progression_sort, Fin.getElem_fin]
    decide +kernel
  exact isSymmetricOfType_unique progression (by decide) i j _ _ h hs

-- Check the exact case disjunction, cardinality bound and named arguments.
example (S : Finset ℚ) (hS : 4 ≤ S.card) (i j : Fin S.card) (h : IsSymmetricOfType S i j) :
    (i.val = 0 ∧ j.val = S.card - 1) ∨ (i.val = 1 ∧ j.val = S.card - 1) ∨
      (i.val = 0 ∧ j.val = S.card - 2) :=
  isSymmetricOfType_cases (S := S) (hS := hS) (i := i) (j := j) (h := h)

private def three : Finset ℚ := ([0, 1, 2] : List ℚ).toFinset

private theorem three_sort : three.sort = [0, 1, 2] :=
  (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)

-- Below the bound, deleting the same last element can give two different types.
example : IsSymmetricOfType three ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
    IsSymmetricOfType three ⟨1, by decide⟩ ⟨2, by decide⟩ := by
  refine ⟨⟨by decide, 1, 1, by decide, ?_⟩, ⟨by decide, 2, 0, by decide, ?_⟩⟩ <;>
    simp only [Finset.orderEmbOfFin_apply, three_sort, Fin.getElem_fin] <;> decide +kernel

-- Check the exact conjunctive API and its named arguments on the ordinary import.
example (S : Finset ℚ) (i j : Fin S.card) (h : IsSymmetricOfType S i j) :
    (i.val = 1 → j.val = S.card - 1 →
        ∃ k : ℚ, 1 < k ∧ IsRatCopy S (zeroGeometricSet S.card k)) ∧
      (i.val = 0 → j.val = S.card - 2 →
        ∃ k : ℚ, 1 < k ∧ IsRatReflection S (zeroGeometricSet S.card k)) :=
  zeroGeometricSet_of_isSymmetricOfType (S := S) (i := i) (j := j) (h := h)

-- Three elements already suffice, even when they form an arithmetic progression.
example : ∃ k : ℚ, 1 < k ∧ IsRatCopy three (zeroGeometricSet three.card k) := by
  have hs : IsSymmetricOfType three ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    refine ⟨by decide, 2, 0, by decide, ?_⟩
    simp only [Finset.orderEmbOfFin_apply, three_sort, Fin.getElem_fin]
    decide +kernel
  exact (zeroGeometricSet_of_isSymmetricOfType _ _ _ hs).1 rfl (by decide)

example : ∃ k : ℚ, 1 < k ∧ IsRatReflection three (zeroGeometricSet three.card k) := by
  have hs : IsSymmetricOfType three ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    refine ⟨by decide, 1 / 2, 1, by norm_num, ?_⟩
    simp only [Finset.orderEmbOfFin_apply, three_sort, Fin.getElem_fin]
    decide +kernel
  exact (zeroGeometricSet_of_isSymmetricOfType _ _ _ hs).2 rfl (by decide)
