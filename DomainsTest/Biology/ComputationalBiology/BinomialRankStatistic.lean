/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.BinomialRankStatistic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the binomial rank statistic for gene-level hit calling
-/

open Domains.Biology.ComputationalBiology.BinomialRankStatistic

/-! A screen of `N = 10` perturbations keeping the top half (`θ = 1 / 2`, the top five), and a gene
with four perturbations at overall ranks `2`, `3`, `8` and `9`, of which the first two pass the
threshold (`P₁ = {0, 1}`), with within-gene ranks `k₁` and binomial masses `b₁`. -/

local notation "R₁" => (![2, 3, 8, 9] : Fin 4 → ℕ)
local notation "P₁" => ({0, 1} : Finset (Fin 4))
local notation "k₁" => (![1, 2, 2, 2] : Fin 4 → ℕ)
local notation "b₁" => (![256 / 625, 1323 / 5000, 96 / 625, 243 / 5000] : Fin 4 → ℝ)

/-- The two passing perturbations have within-gene ranks `1` and `2` and sit at the fractions
`2 / 10` and `3 / 10` of the ranked list, so their binomial masses are
`4 * (1 / 5) * (4 / 5) ^ 3 = 256 / 625` and `6 * (3 / 10) ^ 2 * (7 / 10) ^ 2 = 1323 / 5000`. The
gene score is the smaller of the two, the mass of the second passing perturbation, so the minimum
is not attained at the first one. -/
example : geneScore 10 (1 / 2) R₁ = some (1323 / 5000) := by
  refine ((geneScore_spec 10 (1 / 2) R₁ P₁ (fun i ↦ by fin_cases i <;> norm_num)
    k₁ (fun i ↦ by fin_cases i <;> decide) b₁
    (fun i ↦ by fin_cases i <;> norm_num [Nat.choose])).2.1 _).mpr
    ⟨by decide, ⟨1, by decide, by norm_num⟩, fun i hi ↦ ?_⟩
  fin_cases hi <;> norm_num

/-- The eligibility rule: a gene with four perturbations at overall ranks `2`, `8`, `9` and `10`
has a single perturbation above the threshold, so it receives no score. -/
example : geneScore 10 (1 / 2) (![2, 8, 9, 10] : Fin 4 → ℕ) = none :=
  (geneScore_spec 10 (1 / 2) (![2, 8, 9, 10] : Fin 4 → ℕ) ({0} : Finset (Fin 4))
    (fun i ↦ by fin_cases i <;> norm_num) _ (fun _ ↦ rfl) _ (fun _ ↦ rfl)).1.mpr (by decide)

/-- Non-vacuity of the within-gene ranks: both passing perturbations have within-gene rank at
least `1`, and the first of them, at overall rank `2`, has within-gene rank `1`, so it takes part
in the minimum. -/
example : (∀ i ∈ P₁, 1 ≤ k₁ i) ∧ k₁ 0 = 1 := by
  obtain ⟨-, -, h1, h2⟩ := geneScore_spec 10 (1 / 2) R₁ P₁ (fun i ↦ by fin_cases i <;> norm_num)
    k₁ (fun i ↦ by fin_cases i <;> decide) b₁
    (fun i ↦ by fin_cases i <;> norm_num [Nat.choose])
  exact ⟨h1, h2 (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 0 (by decide)
    (fun j hj ↦ by fin_cases hj <;> decide)⟩

/-! A ranking with tied ranks, which a ranked list of distinct perturbations does not produce:
`2, 2, 8, 9`. -/

local notation "R₃" => (![2, 2, 8, 9] : Fin 4 → ℕ)

/-- The distinctness of the overall ranks is needed for the within-gene rank `1` of the first
passing perturbation: with two perturbations tied at rank `2`, each counts the other, so both
take the within-gene rank `2`. -/
example : ∀ i ∈ P₁, (Finset.filter (fun j ↦ R₃ j ≤ R₃ i) P₁).card = 2 := by
  intro i hi
  fin_cases hi <;> decide

/-! A second ranking of the same gene's perturbations, `1, 2, 8, 9`, which moves the two passing
ones higher in the experiment. -/

local notation "R₂" => (![1, 2, 8, 9] : Fin 4 → ℕ)
local notation "b₂" => (![729 / 2500, 96 / 625, 96 / 625, 243 / 5000] : Fin 4 → ℝ)

/-- The second ranking moves the gene's first two perturbations to the overall ranks `1` and `2`,
which lowers its score to `6 * (2 / 10) ^ 2 * (8 / 10) ^ 2 = 96 / 625`. -/
example : geneScore 10 (1 / 2) R₂ = some (96 / 625) := by
  refine ((geneScore_spec 10 (1 / 2) R₂ P₁ (fun i ↦ by fin_cases i <;> norm_num)
    k₁ (fun i ↦ by fin_cases i <;> decide) b₂
    (fun i ↦ by fin_cases i <;> norm_num [Nat.choose])).2.1 _).mpr
    ⟨by decide, ⟨1, by decide, by norm_num⟩, fun i hi ↦ ?_⟩
  fin_cases hi <;> norm_num
