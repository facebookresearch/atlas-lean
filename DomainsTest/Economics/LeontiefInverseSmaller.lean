/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LeontiefInverseSmaller

@[expose] public section

namespace DomainsTest.Economics.LeontiefInverseSmaller

open Matrix MathlibExt.Economics.LeontiefInverseSmallerWanted

noncomputable def α₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 1 / 8; 1 / 8, 1 / 4]

noncomputable def β₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 8, 1 / 8; 1 / 8, 1 / 8]

theorem test_rowSum_ge_concrete :
    IsUnit (1 - α₂) ∧ IsUnit (1 - β₂) ∧
      (∑ j, (1 - β₂)⁻¹ 0 j ≥ ∑ j, (1 - α₂)⁻¹ 0 j - 8 / 25) ∧
      (∑ j, (1 - β₂)⁻¹ 1 j ≥ ∑ j, (1 - α₂)⁻¹ 1 j - 8 / 25) := by
  have hβ0 : ∀ i j, 0 ≤ β₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [β₂]
  have hle : ∀ i j, β₂ i j ≤ α₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [β₂, α₂] <;> norm_num
  have hα : ∀ i, ∑ j, α₂ i j ≤ 3 / 8 := by
    intro i
    fin_cases i <;> simp [α₂, Fin.sum_univ_two] <;> norm_num
  have hdiff : ∀ i, ∑ j, (α₂ i j - β₂ i j) ≤ 1 / 8 := by
    intro i
    fin_cases i <;> simp [α₂, β₂, Fin.sum_univ_two] <;> norm_num
  have hmain := leontiefInverseSmaller_rowSum_ge 2 α₂ β₂ (3 / 8) (1 / 8)
    hβ0 hle (by norm_num) hα (by norm_num) hdiff
  obtain ⟨hUα, hUβ, hbound⟩ := hmain
  have herr : (1 / 8 : ℝ) / (1 - 3 / 8) ^ 2 = 8 / 25 := by norm_num
  refine ⟨hUα, hUβ, ?_, ?_⟩
  · have h := hbound 0
    rw [herr] at h
    exact h
  · have h := hbound 1
    rw [herr] at h
    exact h

theorem test_zeroDiff_forces_eq (β : Matrix (Fin 2) (Fin 2) ℝ)
    (hβ0 : ∀ i j, 0 ≤ β i j) (hle : ∀ i j, β i j ≤ α₂ i j)
    (hdiff : ∀ i, ∑ j, (α₂ i j - β i j) ≤ 0) :
    β = α₂ ∧ IsUnit (1 - α₂) ∧ IsUnit (1 - β) := by
  have hα : ∀ i, ∑ j, α₂ i j ≤ 3 / 8 := by
    intro i
    fin_cases i <;> simp [α₂, Fin.sum_univ_two] <;> norm_num
  have heq : β = α₂ := by
    ext k l
    have hD0 : ∀ j, 0 ≤ α₂ k j - β k j := fun j => sub_nonneg.mpr (hle k j)
    have hsum0 : ∑ j, (α₂ k j - β k j) = 0 :=
      le_antisymm (hdiff k) (Finset.sum_nonneg fun j _ => hD0 j)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hD0 j).mp hsum0 l
      (Finset.mem_univ l)
    exact (sub_eq_zero.mp hall).symm
  have hmain := leontiefInverseSmaller_rowSum_ge 2 α₂ β (3 / 8) 0
    hβ0 hle (by norm_num) hα le_rfl hdiff
  obtain ⟨hUα, hUβ, -⟩ := hmain
  exact ⟨heq, hUα, hUβ⟩

end DomainsTest.Economics.LeontiefInverseSmaller
