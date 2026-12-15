/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.StrandSymmetricIdentifiability
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for two-taxon identifiability of strand-symmetric Markov models

The base model has root frequencies `(0.1, 0.2, 0.3, 0.4)` and transition
matrices `M₀ i j = (if i = j then 2 / 5 else 1 / 5)`, which are
strand-symmetric, row-stochastic and invertible. Two non-degenerate relabelings
are tested: swapping the complementary states within one pair
(`σ₀ = swap 0 3`) and exchanging the two complementary pairs
(`σ₁ = swap 0 1 * swap 2 3`). In each case the relabeled model satisfies all
hypotheses, shares the same joint leaf distribution, genuinely differs from
the base model, and the theorem recovers the relabeling permutation.

Source: Benjamin D. Kaehler, "Full Reconstruction of Non-Stationary
Strand-Symmetric Models on Rooted Phylogenies", arXiv:1610.05057 (2016),
Section 3, Definitions 3.1–3.2 and Lemma 3.1,
https://doi.org/10.48550/arXiv.1610.05057.
-/

namespace DomainsTest.Biology.StrandSymmetricIdentifiability

open WantedExt.Biology.StrandSymmetricIdentifiabilityWanted

/-- Case split on `Fin 4` into clean literals. -/
private theorem fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Base root frequencies `(0.1, 0.2, 0.3, 0.4)`. -/
private noncomputable def π₀ : Fin 4 → ℝ := ![1/10, 2/10, 3/10, 4/10]

/-- Base transition matrix: `2 / 5` on the diagonal, `1 / 5` off it. -/
private noncomputable def M₀ : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then 2/5 else 1/5

/-- Inverse of the base transition matrix: `4` on the diagonal, `-1` off it. -/
private noncomputable def N₀ : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then 4 else -1

/-- The base frequencies sum to one. -/
private theorem hπ₀_sum : ∑ i, π₀ i = 1 := by
  norm_num [π₀, Fin.sum_univ_four]

/-- The base frequencies are compositionally asymmetric. -/
private theorem hπ₀_asymm : CompositionallyAsymmetric π₀ :=
  ⟨fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num [π₀],
    by norm_num [π₀], by norm_num [π₀], by norm_num [π₀], by norm_num [π₀]⟩

/-- The base transition matrix is row-stochastic. -/
private theorem hM₀_stoch : M₀ ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [M₀]
    split_ifs <;> norm_num
  · intro i
    simp only [M₀, Fin.sum_univ_four]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> norm_num

/-- The base transition matrix is strand-symmetric. -/
private theorem hM₀_symm : StrandSymmetric M₀ := by
  intro i j
  simp only [M₀]
  by_cases h : i = j
  · subst h
    simp
  · have h2 : i.rev ≠ j.rev := fun hcon => h (Fin.rev_injective hcon)
    simp [h, h2]

/-- The base transition matrix is invertible, with inverse `N₀`. -/
private theorem hM₀_inv : IsUnit M₀ := by
  apply IsUnit.of_mul_eq_one N₀
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num [M₀, N₀]

/-- Within-pair exchange of the first complementary pair. -/
private def σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 3

private theorem σ₀_0 : σ₀ 0 = 3 := by decide
private theorem σ₀_1 : σ₀ 1 = 1 := by decide
private theorem σ₀_2 : σ₀ 2 = 2 := by decide
private theorem σ₀_3 : σ₀ 3 = 0 := by decide

/-- The within-pair exchange commutes with complementation. -/
private theorem σ₀_comm : Commute σ₀ Fin.revPerm := by
  have hEq : σ₀ * Fin.revPerm = Fin.revPerm * σ₀ := by
    apply Equiv.ext
    intro i
    simp only [Equiv.Perm.mul_apply]
    fin_cases i <;> decide
  exact hEq

/-- The within-pair exchange commutes with complementation, pointwise. -/
private theorem hcomm₀ : ∀ i, σ₀ i.rev = (σ₀ i).rev := by
  intro i
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> decide

/-- Relabeled root frequencies under the within-pair exchange. -/
private noncomputable def π₁ : Fin 4 → ℝ := fun i => π₀ (σ₀ i)

/-- Relabeled transition matrix under the within-pair exchange. -/
private noncomputable def M₁ : Matrix (Fin 4) (Fin 4) ℝ := fun i j => M₀ (σ₀ i) j

/-- Inverse of the relabeled transition matrix. -/
private noncomputable def N₁ : Matrix (Fin 4) (Fin 4) ℝ := fun i j => N₀ i (σ₀ j)

/-- The relabeled frequencies sum to one. -/
private theorem hπ₁_sum : ∑ i, π₁ i = 1 := by
  norm_num [π₁, π₀, Fin.sum_univ_four, σ₀_0, σ₀_1, σ₀_2, σ₀_3]

/-- The relabeled frequencies are compositionally asymmetric. -/
private theorem hπ₁_asymm : CompositionallyAsymmetric π₁ :=
  ⟨fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [π₁, π₀, σ₀_0, σ₀_1, σ₀_2, σ₀_3],
    by norm_num [π₁, π₀, σ₀_0, σ₀_3],
    by norm_num [π₁, π₀, σ₀_1, σ₀_2],
    by norm_num [π₁, π₀, σ₀_0, σ₀_3, σ₀_1, σ₀_2],
    by norm_num [π₁, π₀, σ₀_0, σ₀_3, σ₀_2, σ₀_1]⟩

/-- The relabeled transition matrix is row-stochastic. -/
private theorem hM₁_stoch : M₁ ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [M₁, M₀]
    split_ifs <;> norm_num
  · intro i
    simp only [M₁, M₀, Fin.sum_univ_four]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · norm_num [σ₀_0]
    · norm_num [σ₀_1]
    · norm_num [σ₀_2]
    · norm_num [σ₀_3]

/-- The relabeled transition matrix is strand-symmetric. -/
private theorem hM₁_symm : StrandSymmetric M₁ := by
  intro i j
  simp only [M₁]
  rw [hcomm₀ i]
  exact hM₀_symm (σ₀ i) j

/-- The relabeled transition matrix is invertible, with inverse `N₁`. -/
private theorem hM₁_inv : IsUnit M₁ := by
  apply IsUnit.of_mul_eq_one N₁
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    norm_num [M₁, M₀, N₁, N₀, σ₀_0, σ₀_1, σ₀_2, σ₀_3]

/-- Both models share the same joint leaf distribution. -/
private theorem hjoint₁ : M₀.transpose * Matrix.diagonal π₀ * M₀
    = M₁.transpose * Matrix.diagonal π₁ * M₁ := by
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact (Equiv.sum_comp σ₀ (fun l => M₀ l j * π₀ l * M₀ l k)).symm

/-- The relabeled frequencies genuinely differ from the base ones. -/
private theorem hdiff₁ : π₁ 0 ≠ π₀ 0 := by
  norm_num [π₁, π₀, σ₀_0]

/-- The theorem applies to the within-pair relabeling. -/
private theorem case1 : ∃ σ : Equiv.Perm (Fin 4), Commute σ Fin.revPerm ∧
    (∀ i, π₁ i = π₀ (σ i)) ∧
    (∀ i j, M₁ i j = M₀ (σ i) j) ∧
    (∀ i j, M₁ i j = M₀ (σ i) j) :=
  parameters_identifiable π₀ π₁ M₀ M₀ M₁ M₁
    hπ₀_sum hπ₀_asymm hM₀_stoch hM₀_stoch hM₀_symm hM₀_symm hM₀_inv hM₀_inv
    hπ₁_sum hπ₁_asymm hM₁_stoch hM₁_stoch hM₁_symm hM₁_symm hM₁_inv hM₁_inv hjoint₁

/-- The recovered permutation sends `0` to `3`. -/
private theorem case1_sigma0 (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ i, π₁ i = π₀ (σ i)) : σ 0 = 3 := by
  have h := hπ 0
  have h10 : π₁ 0 = 4/10 := by norm_num [π₁, π₀, σ₀_0]
  rw [h10] at h
  rcases fin4_cases (σ 0) with h' | h' | h' | h'
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h
  · exact h'

/-- The recovered permutation fixes `1`. -/
private theorem case1_sigma1 (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ i, π₁ i = π₀ (σ i)) : σ 1 = 1 := by
  have h := hπ 1
  have h11 : π₁ 1 = 2/10 := by norm_num [π₁, π₀, σ₀_1]
  rw [h11] at h
  rcases fin4_cases (σ 1) with h' | h' | h' | h'
  · rw [h'] at h
    norm_num [π₀] at h
  · exact h'
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h

/-- The recovered permutation fixes `2`. -/
private theorem case1_sigma2 (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ i, π₁ i = π₀ (σ i)) : σ 2 = 2 := by
  have h := hπ 2
  have h12 : π₁ 2 = 3/10 := by norm_num [π₁, π₀, σ₀_2]
  rw [h12] at h
  rcases fin4_cases (σ 2) with h' | h' | h' | h'
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h
  · exact h'
  · rw [h'] at h
    norm_num [π₀] at h

/-- The recovered permutation sends `3` to `0`. -/
private theorem case1_sigma3 (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ i, π₁ i = π₀ (σ i)) : σ 3 = 0 := by
  have h := hπ 3
  have h13 : π₁ 3 = 1/10 := by norm_num [π₁, π₀, σ₀_3]
  rw [h13] at h
  rcases fin4_cases (σ 3) with h' | h' | h' | h'
  · exact h'
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h

/-- The witness acts as the within-pair exchange on every state. -/
example : ∃ σ : Equiv.Perm (Fin 4), Commute σ Fin.revPerm ∧
    σ 0 = 3 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 0 := by
  obtain ⟨σ, hComm, hπ, -, -⟩ := case1
  exact ⟨σ, hComm, case1_sigma0 σ hπ, case1_sigma1 σ hπ, case1_sigma2 σ hπ,
    case1_sigma3 σ hπ⟩

/-- Exchange of the two complementary pairs. -/
private def σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private theorem σ₁_0 : σ₁ 0 = 1 := by decide
private theorem σ₁_1 : σ₁ 1 = 0 := by decide
private theorem σ₁_2 : σ₁ 2 = 3 := by decide
private theorem σ₁_3 : σ₁ 3 = 2 := by decide

/-- The pair exchange commutes with complementation. -/
private theorem σ₁_comm : Commute σ₁ Fin.revPerm := by
  have hEq : σ₁ * Fin.revPerm = Fin.revPerm * σ₁ := by
    apply Equiv.ext
    intro i
    simp only [Equiv.Perm.mul_apply]
    fin_cases i <;> decide
  exact hEq

/-- The pair exchange commutes with complementation, pointwise. -/
private theorem hcomm₁ : ∀ i, σ₁ i.rev = (σ₁ i).rev := by
  intro i
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> decide

/-- Relabeled root frequencies under the pair exchange. -/
private noncomputable def π₂ : Fin 4 → ℝ := fun i => π₀ (σ₁ i)

/-- Relabeled transition matrix under the pair exchange. -/
private noncomputable def M₂ : Matrix (Fin 4) (Fin 4) ℝ := fun i j => M₀ (σ₁ i) j

/-- Inverse of the relabeled transition matrix. -/
private noncomputable def N₂ : Matrix (Fin 4) (Fin 4) ℝ := fun i j => N₀ i (σ₁ j)

/-- The relabeled frequencies sum to one. -/
private theorem hπ₂_sum : ∑ i, π₂ i = 1 := by
  norm_num [π₂, π₀, Fin.sum_univ_four, σ₁_0, σ₁_1, σ₁_2, σ₁_3]

/-- The relabeled frequencies are compositionally asymmetric. -/
private theorem hπ₂_asymm : CompositionallyAsymmetric π₂ :=
  ⟨fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [π₂, π₀, σ₁_0, σ₁_1, σ₁_2, σ₁_3],
    by norm_num [π₂, π₀, σ₁_0, σ₁_3],
    by norm_num [π₂, π₀, σ₁_1, σ₁_2],
    by norm_num [π₂, π₀, σ₁_0, σ₁_3, σ₁_1, σ₁_2],
    by norm_num [π₂, π₀, σ₁_0, σ₁_3, σ₁_2, σ₁_1]⟩

/-- The relabeled transition matrix is row-stochastic. -/
private theorem hM₂_stoch : M₂ ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [M₂, M₀]
    split_ifs <;> norm_num
  · intro i
    simp only [M₂, M₀, Fin.sum_univ_four]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · norm_num [σ₁_0]
    · norm_num [σ₁_1]
    · norm_num [σ₁_2]
    · norm_num [σ₁_3]

/-- The relabeled transition matrix is strand-symmetric. -/
private theorem hM₂_symm : StrandSymmetric M₂ := by
  intro i j
  simp only [M₂]
  rw [hcomm₁ i]
  exact hM₀_symm (σ₁ i) j

/-- The relabeled transition matrix is invertible, with inverse `N₂`. -/
private theorem hM₂_inv : IsUnit M₂ := by
  apply IsUnit.of_mul_eq_one N₂
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    norm_num [M₂, M₀, N₂, N₀, σ₁_0, σ₁_1, σ₁_2, σ₁_3]

/-- Both models share the same joint leaf distribution. -/
private theorem hjoint₂ : M₀.transpose * Matrix.diagonal π₀ * M₀
    = M₂.transpose * Matrix.diagonal π₂ * M₂ := by
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact (Equiv.sum_comp σ₁ (fun l => M₀ l j * π₀ l * M₀ l k)).symm

/-- The relabeled frequencies genuinely differ from the base ones. -/
private theorem hdiff₂ : π₂ 0 ≠ π₀ 0 := by
  norm_num [π₂, π₀, σ₁_0]

/-- The theorem applies to the pair-exchange relabeling. -/
private theorem case2 : ∃ σ : Equiv.Perm (Fin 4), Commute σ Fin.revPerm ∧
    (∀ i, π₂ i = π₀ (σ i)) ∧
    (∀ i j, M₂ i j = M₀ (σ i) j) ∧
    (∀ i j, M₂ i j = M₀ (σ i) j) :=
  parameters_identifiable π₀ π₂ M₀ M₀ M₂ M₂
    hπ₀_sum hπ₀_asymm hM₀_stoch hM₀_stoch hM₀_symm hM₀_symm hM₀_inv hM₀_inv
    hπ₂_sum hπ₂_asymm hM₂_stoch hM₂_stoch hM₂_symm hM₂_symm hM₂_inv hM₂_inv hjoint₂

/-- The recovered permutation sends `0` to `1`. -/
private theorem case2_sigma0 (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ i, π₂ i = π₀ (σ i)) : σ 0 = 1 := by
  have h := hπ 0
  have h20 : π₂ 0 = 2/10 := by norm_num [π₂, π₀, σ₁_0]
  rw [h20] at h
  rcases fin4_cases (σ 0) with h' | h' | h' | h'
  · rw [h'] at h
    norm_num [π₀] at h
  · exact h'
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h

/-- The recovered permutation sends `1` to `0`. -/
private theorem case2_sigma1 (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ i, π₂ i = π₀ (σ i)) : σ 1 = 0 := by
  have h := hπ 1
  have h21 : π₂ 1 = 1/10 := by norm_num [π₂, π₀, σ₁_1]
  rw [h21] at h
  rcases fin4_cases (σ 1) with h' | h' | h' | h'
  · exact h'
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h

/-- The recovered permutation sends `2` to `3`. -/
private theorem case2_sigma2 (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ i, π₂ i = π₀ (σ i)) : σ 2 = 3 := by
  have h := hπ 2
  have h22 : π₂ 2 = 4/10 := by norm_num [π₂, π₀, σ₁_2]
  rw [h22] at h
  rcases fin4_cases (σ 2) with h' | h' | h' | h'
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h
  · exact h'

/-- The recovered permutation sends `3` to `2`. -/
private theorem case2_sigma3 (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ i, π₂ i = π₀ (σ i)) : σ 3 = 2 := by
  have h := hπ 3
  have h23 : π₂ 3 = 3/10 := by norm_num [π₂, π₀, σ₁_3]
  rw [h23] at h
  rcases fin4_cases (σ 3) with h' | h' | h' | h'
  · rw [h'] at h
    norm_num [π₀] at h
  · rw [h'] at h
    norm_num [π₀] at h
  · exact h'
  · rw [h'] at h
    norm_num [π₀] at h

/-- The witness acts as the pair exchange on every state. -/
example : ∃ σ : Equiv.Perm (Fin 4), Commute σ Fin.revPerm ∧
    σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 2 := by
  obtain ⟨σ, hComm, hπ, -, -⟩ := case2
  exact ⟨σ, hComm, case2_sigma0 σ hπ, case2_sigma1 σ hπ, case2_sigma2 σ hπ,
    case2_sigma3 σ hπ⟩

end DomainsTest.Biology.StrandSymmetricIdentifiability
