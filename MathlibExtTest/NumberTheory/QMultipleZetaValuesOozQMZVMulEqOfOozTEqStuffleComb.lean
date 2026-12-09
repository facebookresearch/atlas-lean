/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVMulEqOfOozTEqStuffleComb

/-!
# Tests for the OOZ quasi-shuffle product

Concrete products check multiplicities, negative coefficients, admissibility,
and uniqueness of the transformed combination.

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
  Theorem 16 (after Castillo Medina, Ebrahimi-Fard and Manchon).
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesOozQMZVMulEqOfOozTEqStuffleComb

private noncomputable def squareCombination : List ℕ →₀ ℚ :=
  2 • Finsupp.single [2, 2] 1 - 2 • Finsupp.single [2, 1] 1 +
    Finsupp.single [4] 1 - Finsupp.single [3] 1

private lemma square_admissible :
    ∀ x ∈ squareCombination.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k ∈ x.head?, 2 ≤ k := by
  classical
  intro x hx
  have hx' : x ∈ ({[2, 2], [2, 1], [4], [3]} : Finset (List ℕ)) := by
    apply Finset.mem_of_subset ?_ hx
    dsimp only [squareCombination]
    apply Finset.Subset.trans Finsupp.support_sub
    intro y hy
    simp only [Finset.mem_union] at hy
    rcases hy with hy | hy
    · rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy | hy
      · rcases Finset.mem_union.mp (Finsupp.support_sub hy) with hy | hy
        · have heq : y = [2, 2] := by simpa using Finsupp.support_smul hy
          simp [heq]
        · have heq : y = [2, 1] := by simpa using Finsupp.support_smul hy
          simp [heq]
      · have heq : y = [4] := by simpa using hy
        simp [heq]
    · have heq : y = [3] := by simpa using hy
      simp [heq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl <;> simp

private lemma square_transform :
    (squareCombination.sum fun x c => c • oozT x) = stuffleComb (oozT [2]) (oozT [2]) := by
  classical
  change Finsupp.linearCombination ℚ oozT squareCombination = _
  have hs : (oozT [2]).support = {[2], [1]} := by
    ext x
    simp only [Finsupp.mem_support_iff, oozT, Finsupp.sub_apply]
    by_cases h₂ : x = [2] <;> by_cases h₁ : x = [1] <;> simp_all
  simp only [stuffleComb, Finsupp.sum, hs]
  simp [squareCombination, oozT, quasiShuffle.eq_1, quasiShuffle.eq_2, quasiShuffle.eq_3]
  ext x
  simp
  ring

example : oozQMZV [2] * oozQMZV [2] =
    2 * oozQMZV [2, 2] - 2 * oozQMZV [2, 1] + oozQMZV [4] - oozQMZV [3] := by
  have h := (oozQMZV_mul_eq_of_oozT_eq_stuffleComb [2] [2]
    (by simp) (by simp) (by simp) (by simp)).2 squareCombination
      square_admissible square_transform
  change Finsupp.linearCombination ℚ oozQMZV squareCombination = _ at h
  simpa [squareCombination, two_smul, two_mul] using h.symm

example (w : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k ∈ x.head?, 2 ≤ k)
    (hT : (w.sum fun x c => c • oozT x) = stuffleComb (oozT [2]) (oozT [2])) :
    w = squareCombination := by
  obtain ⟨z, hz, huniq⟩ := (oozQMZV_mul_eq_of_oozT_eq_stuffleComb [2] [2]
    (by simp) (by simp) (by simp) (by simp)).1
  exact (huniq w ⟨hw, hT⟩).trans (huniq squareCombination ⟨square_admissible, square_transform⟩).symm

private def interiorTerms : List (List ℕ × ℚ) :=
  [([2, 1, 2], 1), ([2, 2, 1], 2), ([2, 1, 1], -3), ([2, 3], 1),
    ([2, 2], -1), ([4, 1], 1), ([3, 1], -1)]

private noncomputable def interiorCombination : List ℕ →₀ ℚ :=
  (interiorTerms.map fun p => Finsupp.single p.1 p.2).sum

private lemma interior_admissible :
    ∀ x ∈ interiorCombination.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k ∈ x.head?, 2 ≤ k := by
  classical
  intro x hx
  have hx' : x ∈ ((interiorTerms.map fun p => Finsupp.single p.1 p.2) :
      Multiset (List ℕ →₀ ℚ)).sum.support := by simpa [interiorCombination] using hx
  obtain ⟨f, hf, hxf⟩ := Finsupp.mem_support_multiset_sum x hx'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hf)
  have heq : x = p.1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hxf)
  subst x
  simp only [interiorTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma interior_transform :
    (interiorCombination.sum fun x c => c • oozT x) =
      stuffleComb (oozT [2, 1]) (oozT [2]) := by
  classical
  have hs (v : List ℕ) : (oozT (2 :: v)).support = {2 :: v, 1 :: v} := by
    ext x
    simp only [Finsupp.mem_support_iff, oozT, Finsupp.sub_apply]
    by_cases h₂ : x = 2 :: v <;> by_cases h₁ : x = 1 :: v <;> simp_all
  change Finsupp.linearCombination ℚ oozT interiorCombination = _
  simp only [stuffleComb, Finsupp.sum, hs]
  simp [interiorCombination, interiorTerms, oozT,
    quasiShuffle.eq_1, quasiShuffle.eq_2, quasiShuffle.eq_3]
  ext x
  simp
  ring

example : oozQMZV [2, 1] * oozQMZV [2] =
    oozQMZV [2, 1, 2] + (2 : ℚ) • oozQMZV [2, 2, 1] + (-3 : ℚ) • oozQMZV [2, 1, 1] +
      oozQMZV [2, 3] - oozQMZV [2, 2] + oozQMZV [4, 1] - oozQMZV [3, 1] := by
  have h := (oozQMZV_mul_eq_of_oozT_eq_stuffleComb [2, 1] [2]
    (by simp) (by simp) (by simp) (by simp)).2 interiorCombination
      interior_admissible interior_transform
  change Finsupp.linearCombination ℚ oozQMZV interiorCombination = _ at h
  simpa [interiorCombination, interiorTerms, map_list_sum, sub_eq_add_neg, add_assoc] using h.symm

example (w : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k ∈ x.head?, 2 ≤ k)
    (hT : (w.sum fun x c => c • oozT x) = stuffleComb (oozT []) (oozT [2])) :
    (w.sum fun x c => c • oozQMZV x) = oozQMZV [2] := by
  simpa [oozQMZV_nil] using (oozQMZV_mul_eq_of_oozT_eq_stuffleComb [] [2]
    (by simp) (by simp) (by simp) (by simp)).2 w hw hT

example (w : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k ∈ x.head?, 2 ≤ k)
    (hT : (w.sum fun x c => c • oozT x) = stuffleComb (oozT [2]) (oozT [])) :
    (w.sum fun x c => c • oozQMZV x) = oozQMZV [2] := by
  simpa [oozQMZV_nil] using (oozQMZV_mul_eq_of_oozT_eq_stuffleComb [2] []
    (by simp) (by simp) (by simp) (by simp)).2 w hw hT

example (w : List ℕ →₀ ℚ)
    (hw : ∀ x ∈ w.support, (∀ k ∈ x, 1 ≤ k) ∧ ∀ k ∈ x.head?, 2 ≤ k)
    (hT : (w.sum fun x c => c • oozT x) = stuffleComb (oozT []) (oozT [])) :
    (w.sum fun x c => c • oozQMZV x) = 1 := by
  simpa [oozQMZV_nil] using (oozQMZV_mul_eq_of_oozT_eq_stuffleComb [] []
    (by simp) (by simp) (by simp) (by simp)).2 w hw hT

example : coeff 2 (oozQMZV [2, 1]) = 1 := by
  have h₁ : Finset.Ioo 0 1 = ∅ := by decide
  have h₂ : Finset.Ioo 0 2 = {1} := by decide
  have h₃ : Finset.Ioo 0 3 = {1, 2} := by decide
  simp [oozQMZV, oozQMZVPartial, h₁, h₂, h₃, mul_assoc, coeff_X_pow_mul']

end MathlibExtTest.NumberTheory.QMultipleZetaValuesOozQMZVMulEqOfOozTEqStuffleComb
