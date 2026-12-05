/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.BUSseq
public import Mathlib.Tactic.NormNum

/-! # Checks for the BUSseq negative-binomial mixture model with expression-dependent dropout -/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.BUSseq.Tests

open MeasureTheory ProbabilityTheory

-- Geometric counts: with size `φ = 1` and mean `μ = 1`, `f_NB(1; 1, 1) = (1/2) (1/2) = 1/4`.
theorem nb_one : negBinomialReal 1 1 1 = 1 / 4 := by
  norm_num [negBinomialReal]

-- The binomial-coefficient form at `φ = 2`, `μ = 2`, `x = 2`: `C(φ + x - 1, x) = C(3, 2) = 3`, and
-- `f_NB(2; 2, 2) = 3 (1/2)² (1/2)² = 3/16`.
theorem choose_form :
    Ring.choose ((2 : ℝ) + (2 : ℕ) - 1) 2 = 3 ∧ negBinomialReal 2 2 2 = 3 / 16 := by
  have hc : Ring.choose ((2 : ℝ) + (2 : ℕ) - 1) 2 = 3 := by
    rw [show (2 : ℝ) + (2 : ℕ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
    norm_num [Nat.choose]
  refine ⟨hc, ?_⟩
  rw [negBinomialReal_eq_choose, hc]
  norm_num [Real.rpow_two]

-- With intercept `0` and log-odds ratio `-log 2`, the counts `0`, `1` and `2` drop out with
-- probabilities `1/2`, `1/3` and `1/5`: highly expressed genes drop out less.
theorem dropout_values :
    dropoutProb 0 (-Real.log 2) 0 = 1 / 2 ∧ dropoutProb 0 (-Real.log 2) 1 = 1 / 3 ∧
      dropoutProb 0 (-Real.log 2) 2 = 1 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dropoutProb, Real.sigmoid_zero]
  · rw [dropoutProb_eq, show (0 : ℝ) + -Real.log 2 * ((1 : ℕ) : ℝ) = -Real.log 2 by push_cast; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · rw [dropoutProb_eq, show (0 : ℝ) + -Real.log 2 * ((2 : ℕ) : ℝ) = -Real.log (2 ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num

-- The logistic curve is pinned down by its values at the counts `0` and `1`.
theorem dropout_params {a b : ℝ} (h₀ : dropoutProb a b 0 = 1 / 2)
    (h₁ : dropoutProb a b 1 = 1 / 3) : a = 0 ∧ b = -Real.log 2 :=
  dropoutProb_params_eq (h₀.trans dropout_values.1.symm) (h₁.trans dropout_values.2.1.symm)

-- With `φ = 1`, `μ = 1`, `γ₀ = 0` and `γ₁ = -log 2`, the observed count `1` has probability
-- `(1 - 1/3) · 1/4 = 1/6`, as a mass and as a measure.
theorem observed_one :
    observedMass 1 1 0 (-Real.log 2) 1 = 1 / 6 ∧
      (entryLaw 1 1 0 (-Real.log 2)).real {1} = 1 / 6 := by
  have h : observedMass 1 1 0 (-Real.log 2) 1 = 1 / 6 := by
    rw [observedMass_of_ne_zero _ _ one_ne_zero, dropout_values.2.1, nb_one]
    norm_num
  exact ⟨h, by rw [entryLaw_real_singleton one_pos zero_le_one, h]⟩

-- Constant dropout `σ(0) = 1/2` with `φ = 1`, `μ = 1`: the observed zero has probability
-- `1/2 + (1/2)(1/2) = 3/4`, of which the dropout mass of positive counts is `1/4`, so an observed
-- zero is a dropout with probability `1/3`.
theorem constant_dropout_zero :
    observedMass 1 1 0 0 0 = 3 / 4 ∧ dropoutMass 1 1 0 0 = 1 / 4 ∧
      dropoutMass 1 1 0 0 / observedMass 1 1 0 0 0 = 1 / 3 := by
  have hz : observedMass 1 1 0 0 0 = 3 / 4 := by
    rw [← entryLaw_real_singleton one_pos zero_le_one, entryLaw_eq_zinbMeasure one_pos zero_le_one,
      zinbMeasure_real_zero _ one_pos zero_le_one,
      show ((unitInterval.sigmoid 0 : unitInterval) : ℝ) = Real.sigmoid 0 from rfl,
      Real.sigmoid_zero]
    norm_num
  have hd : dropoutMass 1 1 0 0 = 1 / 4 := by
    have h := observedMass_zero (φ := 1) (μ := 1) 0 0
    rw [hz] at h
    norm_num at h
    linarith
  exact ⟨hz, hd, by rw [hz, hd]; norm_num⟩

-- Constant dropout `σ(0) = 1/2` with `φ = 1`, `μ = 1`: mean `1/2` and variance
-- `(1/2)(1 + 1) + (1/2)(1/2) = 5/4`, so the observed counts are overdispersed.
theorem constant_dropout_moments :
    ∫ y, (y : ℝ) ∂entryLaw 1 1 0 0 = 1 / 2 ∧
      variance (fun y : ℕ => (y : ℝ)) (entryLaw 1 1 0 0) = 5 / 4 := by
  rw [integral_entryLaw_of_gamma₁_eq_zero one_pos zero_le_one,
    variance_entryLaw_of_gamma₁_eq_zero one_pos zero_le_one, Real.sigmoid_zero]
  norm_num

-- With mean `0` the true count is `0`, so every observation is zero whatever the dropout curve.
theorem mean_zero (γ₀ γ₁ : ℝ) : observedMass 1 0 γ₀ γ₁ 0 = 1 ∧ observedMass 1 0 γ₀ γ₁ 3 = 0 := by
  constructor
  · rw [observedMass_zero]
    simp [dropoutMass, negBinomialReal_mean_zero one_pos]
  · rw [observedMass_of_ne_zero _ _ (by norm_num), negBinomialReal_mean_zero one_pos]
    simp

/-- A two-batch, two-type, one-gene parameter set with two cells per batch: cell-type effect
`log 2`, batch effect `log 3` and size factor `log 5` for the second cell of each batch. -/
def ex : Params 2 2 1 (fun _ => 2) where
  π b k := if b = 0 then (if k = 0 then 1 / 4 else 3 / 4) else 1 / 2
  α _ := 0
  β _ k := if k = 0 then 0 else Real.log 2
  ν b _ := if b = 0 then 0 else Real.log 3
  δ _ i := if i = 0 then 0 else Real.log 5
  φ _ _ := 1
  γ₀ _ := 0
  γ₁ _ := -Real.log 2
  π_nonneg b k := by split_ifs <;> norm_num
  sum_π b := by fin_cases b <;> norm_num [Fin.sum_univ_two]
  φ_pos _ _ := one_pos
  β_first _ _ := by simp
  ν_first _ _ := by simp
  δ_first _ _ := by simp

-- The mean of the second cell of the second batch for the second cell type is `2 · 3 · 5 = 30`.
theorem ex_mean : ex.mean 1 1 0 1 = 30 := by
  norm_num [Params.mean, Params.logMean, ex, Real.exp_add, Real.exp_log]

-- The ratio of the two cell types' means is `2` in both batches and both cells.
theorem ex_ratio :
    ex.mean 0 0 0 1 / ex.mean 0 0 0 0 = 2 ∧ ex.mean 1 1 0 1 / ex.mean 1 1 0 0 = 2 := by
  simp only [Params.mean_div_mean]
  norm_num [ex, Real.exp_log]

-- Any parameter set with the same means as `ex` has its cell-type, batch and size effects.
theorem ex_identified (P : Params 2 2 1 (fun _ => 2))
    (h : ∀ b i g k, P.mean b i g k = ex.mean b i g k) :
    P.β 0 1 = Real.log 2 ∧ P.ν 1 0 = Real.log 3 ∧ P.δ 1 1 = Real.log 5 := by
  obtain ⟨-, hβ, hν, hδ⟩ := Params.effects_eq_of_mean_eq (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num) h
  refine ⟨?_, ?_, ?_⟩
  · rw [hβ]
    simp [ex]
  · rw [hν]
    simp [ex]
  · rw [hδ]
    simp [ex]

/-- One batch with one cell and one gene, two equally likely cell types with means `1` and `2`,
size `1` and constant dropout `σ(0) = 1/2`. -/
def ex1 : Params 1 2 1 (fun _ => 1) where
  π _ _ := 1 / 2
  α _ := 0
  β _ k := if k = 0 then 0 else Real.log 2
  ν _ _ := 0
  δ _ _ := 0
  φ _ _ := 1
  γ₀ _ := 0
  γ₁ _ := 0
  π_nonneg _ _ := by norm_num
  sum_π _ := by norm_num [Fin.sum_univ_two]
  φ_pos _ _ := one_pos
  β_first _ _ := by simp
  ν_first _ _ := rfl
  δ_first _ _ := rfl

-- Observing the count `1`: `P(Y = 1 | k) = (1/2) f_NB(1; 1, μ_k)` is `1/8` for `μ = 1` and `1/9`
-- for `μ = 2`, so the cell-type mixture gives `L_o = (1/8 + 1/9) / 2 = 17/144`, which is the
-- probability of the data under the model.
theorem ex1_likelihood :
    ex1.likelihood (fun _ _ _ => 1) = 17 / 144 ∧
      ex1.dataLaw.real {fun _ _ => 1} = 17 / 144 := by
  have h : ex1.likelihood (fun _ _ _ => 1) = 17 / 144 := by
    simp only [Params.likelihood, Params.cellMass, Params.entryMass, Fin.sum_univ_two,
      Finset.univ_unique, Finset.prod_singleton, observedMass_of_ne_zero _ _ one_ne_zero]
    norm_num [ex1, dropoutProb, Params.mean, Params.logMean, Real.sigmoid_zero, negBinomialReal,
      Real.exp_log]
  exact ⟨h, by rw [← h]; exact ex1.dataLaw_real_singleton (fun _ _ _ => 1)⟩

-- With no batches the likelihood is the empty product `1`.
theorem no_batches {K G : ℕ} {n : Fin 0 → ℕ} (P : Params 0 K G n)
    (y : (b : Fin 0) → Fin (n b) → Fin G → ℕ) : P.likelihood y = 1 := by
  simp [Params.likelihood]

end Domains.Biology.Omics.BUSseq.Tests
