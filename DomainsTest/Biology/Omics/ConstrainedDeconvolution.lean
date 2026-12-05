/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ConstrainedDeconvolution
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for constrained least-squares deconvolution with an uncharacterized remainder
-/

open Matrix Domains.Biology.Omics.ConstrainedDeconvolution

/-- A fraction vector in the constraint set that reproduces the sample exactly, `S *ᵥ F = m`, is an
estimate, as its objective is `0`. -/
private theorem isDeconvolutionEstimate_of_mulVec_eq {G C : ℕ} {S : Matrix (Fin G) (Fin C) ℝ}
    {m : Fin G → ℝ} {F : Fin C → ℝ} (hS : ∀ g c, 0 ≤ S g c) (h0 : ∀ c, 0 ≤ F c)
    (h1 : ∑ c, F c ≤ 1) (hF : S *ᵥ F = m) : IsDeconvolutionEstimate S m F :=
  ⟨hS, h0, h1, fun _ _ _ ↦ by
    simpa [hF] using Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) ↦ sq_nonneg _⟩

/-- The identity signature of two cell types is nonnegative and has full column rank `2`. -/
private theorem one_nonneg_and_rank :
    (∀ g c, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) g c) ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 :=
  ⟨fun g c ↦ by fin_cases g <;> fin_cases c <;> simp, by simp [rank_one]⟩

/-- Non-vacuity: with the identity signature, the sample `(1/4, 1/2)` has the estimate
`(1/4, 1/2)`, which is the only one, as the signature has full column rank; the modelled types
explain `3/4` of the signal, leaving `1/4` uncharacterized. -/
example : IsDeconvolutionEstimate 1 ![1 / 4, 1 / 2] ![1 / 4, 1 / 2] ∧
    (∀ F, IsDeconvolutionEstimate 1 ![1 / 4, 1 / 2] F → F = ![1 / 4, 1 / 2]) ∧
    ∑ c, (![1 / 4, 1 / 2] : Fin 2 → ℝ) c = 3 / 4 := by
  have hest : IsDeconvolutionEstimate 1 ![1 / 4, 1 / 2] ![1 / 4, 1 / 2] :=
    isDeconvolutionEstimate_of_mulVec_eq one_nonneg_and_rank.1
      (fun c ↦ by fin_cases c <;> norm_num) (by norm_num [Fin.sum_univ_two]) (by simp)
  refine ⟨hest, fun F hF ↦ ?_, by norm_num [Fin.sum_univ_two]⟩
  exact ((isDeconvolutionEstimate_spec one_nonneg_and_rank.1 _).2.2.1
    one_nonneg_and_rank.2).2 F _ hF hest

/-- Non-vacuity of the mRNA-content correction: with contents `n = (1, 2)`, the estimate
`(1/4, 1/2)` becomes `F' = (1/4, 1/4)` with `f' = 1/2`, and `F'' = (3/8, 3/8)`, which keeps the
total `3/4` and the ratio `(1/4 / 1) / (1/2 / 2) = 1`. -/
example : ∑ c, (![3 / 8, 3 / 8] : Fin 2 → ℝ) c = ∑ c, (![1 / 4, 1 / 2] : Fin 2 → ℝ) c ∧
    (![3 / 8, 3 / 8] : Fin 2 → ℝ) 0 / (![3 / 8, 3 / 8] : Fin 2 → ℝ) 1 =
      ((![1 / 4, 1 / 2] : Fin 2 → ℝ) 0 / (![1, 2] : Fin 2 → ℝ) 0) /
        ((![1 / 4, 1 / 2] : Fin 2 → ℝ) 1 / (![1, 2] : Fin 2 → ℝ) 1) := by
  have hest : IsDeconvolutionEstimate 1 ![1 / 4, 1 / 2] ![1 / 4, 1 / 2] :=
    isDeconvolutionEstimate_of_mulVec_eq one_nonneg_and_rank.1
      (fun c ↦ by fin_cases c <;> norm_num) (by norm_num [Fin.sum_univ_two]) (by simp)
  obtain ⟨-, hsum, hratio⟩ :=
    ((isDeconvolutionEstimate_spec one_nonneg_and_rank.1 _).2.2.2 _ hest).2 ![1, 2] ![3 / 8, 3 / 8]
      (fun c ↦ by fin_cases c <;> norm_num) (by norm_num [Fin.sum_univ_two])
      (fun c ↦ by fin_cases c <;> norm_num [Fin.sum_univ_two])
  exact ⟨hsum, hratio 0 1 (by norm_num)⟩

/-- The constraint `∑ c, F c ≤ 1` can bind: with the identity signature, the sample `(1, 1)` has
the estimate `(1/2, 1/2)`, whose fractions sum to one and leave no uncharacterized remainder;
the sample itself, with sum `2`, lies outside the constraint set. -/
example : IsDeconvolutionEstimate 1 ![1, 1] ![1 / 2, 1 / 2] := by
  refine ⟨one_nonneg_and_rank.1, fun c ↦ by fin_cases c <;> norm_num,
    by norm_num [Fin.sum_univ_two], fun F' h0 h1 ↦ ?_⟩
  simp only [one_mulVec, Fin.sum_univ_two] at h1 ⊢
  norm_num
  nlinarith [sq_nonneg (F' 0 - F' 1), h0 0, h0 1]

/-- Full column rank is needed for uniqueness: the signature `(1 1)` of rank one gives the sample
`(1/2)` the two estimates `(1/2, 0)` and `(0, 1/2)`. -/
example : IsDeconvolutionEstimate !![1, 1] ![1 / 2] ![1 / 2, 0] ∧
    IsDeconvolutionEstimate !![1, 1] ![1 / 2] ![0, 1 / 2] ∧
    (![1 / 2, 0] : Fin 2 → ℝ) ≠ ![0, 1 / 2] := by
  have hS : ∀ g c, 0 ≤ (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) g c := fun g c ↦ by
    fin_cases g; fin_cases c <;> norm_num
  refine ⟨isDeconvolutionEstimate_of_mulVec_eq hS (fun c ↦ by fin_cases c <;> norm_num)
      (by norm_num [Fin.sum_univ_two]) ?_,
    isDeconvolutionEstimate_of_mulVec_eq hS (fun c ↦ by fin_cases c <;> norm_num)
      (by norm_num [Fin.sum_univ_two]) ?_, fun h ↦ by simpa using congrFun h 0⟩ <;>
  · ext g; fin_cases g; norm_num [mulVec, dotProduct, Fin.sum_univ_two]
