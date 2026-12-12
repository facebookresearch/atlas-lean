/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.CrossTraitLaplacian

/-!
# Tests for cross-trait Laplacian-penalized regression

Two individual traits with identity designs share two SNPs and one summary trait. Unequal
positive edge weights and differing effects give nonzero penalties; unused individual-weight
entries are negative. Tests exclude a concrete candidate for both sparsity choices, recover a
zero-coupling Lasso minimizer, compute the MCP limit and Laplacian energy, derive a convexity
bound, and check zero sparsity.

Source: W. Chung et al., "Efficient cross-trait penalized regression increases
prediction accuracy in large cohorts using secondary phenotypes", Nature
Communications 10 (2019), Methods, "Prediction model", "Sparsity penalty", and
"Cross-trait penalty", equations (1)–(3),
https://doi.org/10.1038/s41467-019-08535-0.
-/

namespace DomainsTest.Biology.StatisticalGenetics.CrossTraitLaplacian

open Matrix MeasureTheory Filter
open WantedExt.Biology.CrossTraitLaplacianWanted
open Cslib.MachineLearning.LeastSquares
open scoped BigOperators Topology

private def regressionData : Data 2 2 1 where
  primary := 0
  n := fun _ => 2
  sampleSize_pos := fun _ => by norm_num
  design := fun _ => 1
  response := ![![4, 2], ![2, 6]]
  intercept := fun _ => 0
  summary := fun _ => ![1, -1]
  individualWeight := fun j k k' => if k < k' then ![2, 3] j else -7
  summaryWeight := fun k _ => ![![1, 2], ![3, 1]] k

private def effects : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![-1, 3]]

private noncomputable def separatedEffects : Fin 2 → Fin 2 → ℝ :=
  ![![7 / 2, 3 / 2], ![3 / 2, 11 / 2]]

private theorem individual_nonneg : ∀ j k k', k < k' →
    0 ≤ regressionData.individualWeight j k k' := by
  intro j k k' h
  fin_cases j <;> norm_num [regressionData, h]

private theorem summary_nonneg : ∀ k m j, 0 ≤ regressionData.summaryWeight k m j := by
  intro k m j
  fin_cases k <;> fin_cases j <;> norm_num [regressionData]

private theorem penalty_nonneg (p : Sparsity) (t : ℝ) :
    0 ≤ coefficientPenalty p (1 / 4) t := by
  cases p with
  | lasso => exact mul_nonneg (by norm_num) (abs_nonneg t)
  | mcp γ =>
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (abs_nonneg t)
        (fun x _ => le_max_right _ _))

private theorem not_estimate (p : Sparsity) (hp : ∀ γ, p = .mcp γ → 0 < γ) :
    effects ∉ estimates regressionData p (1 / 4) 2 := by
  intro hm
  have hmin := ((crossTrait_penalized_leastSquares regressionData individual_nonneg
    summary_nonneg p hp (1 / 4) 2 (by norm_num) (by norm_num)).1 effects).mp hm
  have h := hmin (Set.mem_univ (fun _ _ => (0 : ℝ)))
  have hz : coefficientPenalty p (1 / 4) 0 = 0 := by
    cases p <;> simp [coefficientPenalty]
  have hn : 0 ≤ ∑ k, ∑ j, coefficientPenalty p (1 / 4) (effects k j) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => penalty_nonneg p (effects k j)
  change (∑ k : Fin 2, (∑ i : Fin 2, (regressionData.response k i -
      regressionData.intercept k - ∑ j : Fin 2, regressionData.design k i j * effects k j) ^ 2) /
      (2 * (regressionData.n k : ℝ))) +
      (∑ k, ∑ j, coefficientPenalty p (1 / 4) (effects k j)) +
      crossTraitPenalty regressionData 2 effects ≤
    (∑ k : Fin 2, (∑ i : Fin 2, (regressionData.response k i -
      regressionData.intercept k - ∑ j : Fin 2, regressionData.design k i j * 0) ^ 2) /
      (2 * (regressionData.n k : ℝ))) +
      (∑ _k : Fin 2, ∑ _j : Fin 2, coefficientPenalty p (1 / 4) 0) +
      crossTraitPenalty regressionData 2 (fun _ _ => 0) at h
  dsimp [regressionData, effects] at h hn
  norm_num [crossTraitPenalty, regressionData, effects, Finset.sum_filter,
    Fin.sum_univ_two, Matrix.one_apply, hz] at h hn
  linarith

example : effects ∉ estimates regressionData .lasso (1 / 4) 2 :=
  not_estimate .lasso (by intro γ h; cases h)

example : effects ∉ estimates regressionData (.mcp 2) (1 / 4) 2 :=
  not_estimate (.mcp 2) (by intro γ h; cases h; norm_num)

example : separatedEffects ∈ estimates regressionData .lasso (1 / 4) 0 := by
  apply ((crossTrait_penalized_leastSquares regressionData individual_nonneg summary_nonneg
    .lasso (by intro γ h; cases h) (1 / 4) 0 (by norm_num) (by norm_num)).2.1
      separatedEffects).mpr
  intro k θ _
  have h := lasso_softThreshold_le (X := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp)
    (regressionData.response k) (lam := 1) (by norm_num) θ
  have hd := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)
  have he : (fun i => softThreshold (1 / 2) (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ
      regressionData.response k) i)) = separatedEffects k := by
    dsimp [regressionData]
    rw [transpose_one, one_mulVec]
    funext i
    fin_cases k <;> fin_cases i <;>
      norm_num [regressionData, separatedEffects, softThreshold]
  rw [he] at hd
  fin_cases k <;> dsimp [traitObjective, regressionData] at hd ⊢ <;>
    norm_num at hd ⊢ <;> exact hd

example : Tendsto (fun γ : ℝ => ∑ k, ∑ j, coefficientPenalty (.mcp γ) (1 / 4) (effects k j))
    atTop (𝓝 (3 / 2)) := by
  have h := (crossTrait_penalized_leastSquares regressionData individual_nonneg summary_nonneg
    .lasso (by intro γ h; cases h) (1 / 4) 2 (by norm_num) (by norm_num)).2.2.1 effects
  convert h using 1
  norm_num [effects, Fin.sum_univ_two]

example (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    objective regressionData .lasso (1 / 4) 2
      (t • effects + (1 - t) • (fun _ _ => 0)) ≤ 62 * t + 22 := by
  have hc := (crossTrait_penalized_leastSquares regressionData individual_nonneg summary_nonneg
    .lasso (by intro γ h; cases h) (1 / 4) 2 (by norm_num) (by norm_num)).2.2.2.1
  have h := hc.2 (Set.mem_univ effects) (Set.mem_univ (fun _ _ => 0)) ht
    (sub_nonneg.mpr ht1) (by ring : t + (1 - t) = 1)
  have he : objective regressionData .lasso (1 / 4) 2 effects = 84 := by
    dsimp [objective, traitObjective, regressionData]
    norm_num [lasso, rss_eq_sum, effects, crossTraitPenalty, regressionData,
      Finset.sum_filter, Fin.sum_univ_two]
  have hz : objective regressionData .lasso (1 / 4) 2 (fun _ _ => 0) = 22 := by
    dsimp [objective, traitObjective, regressionData]
    norm_num [lasso, rss_eq_sum, crossTraitPenalty, regressionData,
      Finset.sum_filter, Fin.sum_univ_two]
  rw [he, hz] at h
  simp only [smul_eq_mul] at h
  nlinarith

example : ∑ j, laplacianEnergy (graphWeights regressionData j)
    (augmentedEffect regressionData effects j) = 76 := by
  have h := (crossTrait_penalized_leastSquares regressionData individual_nonneg summary_nonneg
    .lasso (by intro γ h; cases h) (1 / 4) 2 (by norm_num) (by norm_num)).2.2.2.2 effects
  have he : crossTraitPenalty regressionData 2 effects = 76 := by
    norm_num [crossTraitPenalty, regressionData, effects, Finset.sum_filter, Fin.sum_univ_two]
  rw [he] at h
  norm_num at h
  simpa only [Fin.sum_univ_two] using h.symm

example : Tendsto (fun γ : ℝ => ∑ k, ∑ j, coefficientPenalty (.mcp γ) 0 (effects k j))
    atTop (𝓝 0) := by
  have h := (crossTrait_penalized_leastSquares regressionData individual_nonneg summary_nonneg
    (.mcp 2) (by intro γ h; cases h; norm_num) 0 2 (by norm_num) (by norm_num)).2.2.1 effects
  simpa using h

example : regressionData.response ∈ estimates regressionData .lasso 0 0 := by
  apply ((crossTrait_penalized_leastSquares regressionData individual_nonneg summary_nonneg
    .lasso (by intro γ h; cases h) 0 0 (by norm_num) (by norm_num)).2.1
      regressionData.response).mpr
  intro k θ _
  have h := rss_le_of_normal (X := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (y := regressionData.response k) (θ₀ := regressionData.response k) (by simp) θ
  have hd := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)
  fin_cases k <;> dsimp [traitObjective, regressionData] at hd ⊢ <;>
    norm_num [lasso] at hd ⊢ <;> exact hd

end DomainsTest.Biology.StatisticalGenetics.CrossTraitLaplacian
