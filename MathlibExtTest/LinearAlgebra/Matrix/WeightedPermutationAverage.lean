/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage
import Mathlib.Tactic.NormNum

open MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage
open scoped BigOperators

-- The formula lemmas, rather than definitional reduction, are the client interface.
example (ν : Law) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    ν.average A = ∑ σ, ν.mass σ * ∏ i, A i (σ i) := by
  fail_if_success rfl
  exact ν.average_def A

example (ν : Law) (i j : Fin 4) :
    ν.marginal i j = ∑ σ, if σ i = j then ν.mass σ else 0 := by
  fail_if_success rfl
  exact ν.marginal_def i j

example (ν : Law) : ν.UniformMarginals ↔ ∀ i j : Fin 4, ν.marginal i j = 1 / 4 := by
  fail_if_success exact Iff.rfl
  exact ν.uniformMarginals_iff

example (ν : Law) (h : ν.UniformMarginals) (i j : Fin 4) : ν.marginal i j = 1 / 4 :=
  (ν.uniformMarginals_iff.mp h) i j

example (ν : Law) : ν.totalVariation = (∑ σ, |ν.mass σ - 1 / 24|) / 2 := by
  fail_if_success rfl
  exact ν.totalVariation_def

example (p : ℝ) (row : Fin 4 → ℝ) :
    rowPowerMean p row = ((∑ j, row j ^ p) / 4) ^ (1 / p) := by
  fail_if_success rfl
  exact rowPowerMean_def p row

example : (∑ σ, Law.uniform.mass σ) = 1 := Law.uniform.sum_mass

example (i j : Fin 4) : Law.uniform.marginal i j = 1 / 4 := Law.uniform_marginal i j

example : Law.uniform.totalVariation = 0 := Law.uniform_totalVariation

private noncomputable def pointLaw (σ : Equiv.Perm (Fin 4)) : Law where
  mass τ := if τ = σ then 1 else 0
  mass_nonneg τ := by split <;> norm_num
  sum_mass := by simp

private def cycle : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

private noncomputable def cycleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if cycle i = j then 1 else 0

-- The matrix of a 3-cycle distinguishes the point mass from both uniform weighting and a
-- transposition of the indexing convention: the 3-cycle is not its inverse.
example : (pointLaw cycle).average cycleMatrix = 1 := by
  simp [cycleMatrix, Law.average_permutationMatrix, pointLaw]

-- Compute both sides independently: Mathlib's permanent selects `cycle⁻¹`, whereas the
-- weighted average selects `cycle` because it indexes from rows to columns.
example : cycleMatrix.permanent = 1 := by
  rw [Matrix.permanent, Finset.sum_eq_single cycle⁻¹]
  · simp [cycleMatrix]
  · intro τ _ hτ
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ cycle⁻¹ i := by
      by_contra h
      exact hτ (Equiv.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : cycle (τ i) ≠ i := fun h => hi (Equiv.Perm.eq_inv_iff_eq.2 h)
    simp [cycleMatrix, this]
  · simp

example : Law.uniform.average cycleMatrix = 1 / 24 := by
  rw [Law.average_def, Finset.sum_eq_single cycle]
  · simp [cycleMatrix]
  · intro τ _ hτ
    obtain ⟨i, hi⟩ : ∃ i, cycle i ≠ τ i := by
      by_contra h
      exact hτ (Equiv.ext fun i => (not_not.mp fun hi => h ⟨i, hi⟩).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [cycleMatrix, hi]), mul_zero]
  · simp

-- Exactly six of the twenty-four permutations send `0` to `0`.
example : Law.uniform.marginal 0 0 = 1 / 4 := by
  have h : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ 0 = 0).card = 6 := by decide
  rw [Law.marginal_def]
  simp only [Law.uniform_mass]
  rw [← Finset.sum_filter, Finset.sum_const, h, nsmul_eq_mul]
  norm_num

-- Checking an unequal pair of laws distinguishes half the ℓ¹ distance from the full sum.
example (σ : Equiv.Perm (Fin 4)) : (pointLaw σ).totalVariation = 23 / 24 := by
  rw [Law.totalVariation_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
  have hrest : ∑ τ ∈ Finset.univ.erase σ, |(pointLaw σ).mass τ - 1 / 24| = 23 * (1 / 24) := by
    rw [Finset.sum_congr rfl fun τ hτ => by
      rw [show (pointLaw σ).mass τ = 0 by simp [pointLaw, Finset.ne_of_mem_erase hτ]]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    norm_num
  rw [hrest, show (pointLaw σ).mass σ = 1 by simp [pointLaw]]
  norm_num

-- A client needs agreement only on nonnegative matrices to identify the law.
example (ν : Law) (h : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 0 ≤ A i j) →
    ν.average A = A.permanent / 24) : ν = Law.uniform :=
  (Law.eq_uniform_iff_average_eq_permanent_div ν).2 h

example : rowPowerMean 1 (fun j => if j = 0 then 8 else 0) = 2 := by
  norm_num [rowPowerMean_one]

example {p : ℝ} (hp : 0 < p) : rowPowerMean p (fun _ => 0) = 0 := rowPowerMean_zero hp

example (ν : Law) (A : Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ j, A 0 j = 0) :
    ν.average A = 0 := ν.average_eq_zero_of_zero_row 0 h
