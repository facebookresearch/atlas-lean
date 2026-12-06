/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MutualExclusivity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Tests for the generative mutual exclusivity model: row probabilities that add up to one, the
marginal row likelihood of a concrete row, an explicit error-free maximum likelihood estimate
compared with a suboptimal parameter pair, a witness of the unattained impurity supremum, the
independence-model estimates, the sign of Vuong's statistic, and the row counts and test
statistic of a two-gene data matrix. -/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.MutualExclusivity

open Finset Domains.Biology.CancerGenomics.MutualExclusivity

/-! ### Row probabilities -/

/-- The row-count likelihoods of three genes at `γ = 1/2`, `δ = 1/4`, `α = 1/10`, `β = 1/5`
(so `d = 1/4 · 4/5 + 3/4 · 1/10 = 11/40`), computed from the formula. -/
example : rowCountLikelihood (1 / 2) (1 / 4) (1 / 10) (1 / 5) 3 0 = 6673 / 16000 ∧
    rowCountLikelihood (1 / 2) (1 / 4) (1 / 10) (1 / 5) 3 1 = 991 / 8000 ∧
    rowCountLikelihood (1 / 2) (1 / 4) (1 / 10) (1 / 5) 3 2 = 963 / 16000 ∧
    rowCountLikelihood (1 / 2) (1 / 4) (1 / 10) (1 / 5) 3 3 = 123 / 4000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rowCountLikelihood, nonExclusiveObservedProb]

/-- The `2³ = 8` rows of three genes have total probability one, computed termwise. -/
example : ∑ k ∈ range 4, ((3 : ℕ).choose k : ℝ) *
    rowCountLikelihood (1 / 2) (1 / 4) (1 / 10) (1 / 5) 3 k = 1 := by
  norm_num [sum_range_succ, rowCountLikelihood, nonExclusiveObservedProb, Nat.choose]

/-- The normalization theorem applied to five genes and arbitrary parameters. -/
example (γ δ α β : ℝ) :
    ∑ k ∈ range 6, ((5 : ℕ).choose k : ℝ) * rowCountLikelihood γ δ α β 5 k = 1 :=
  sum_choose_mul_rowCountLikelihood (by norm_num) γ δ α β

/-- The row likelihoods of two genes add up to one. -/
example (γ δ α β : ℝ) : ∑ y : Fin 2 → Bool, rowLikelihood γ δ α β y = 1 :=
  sum_rowLikelihood (by norm_num) γ δ α β

/-- The row `(1, 0, 1)` has the probability of a row with two ones. -/
example (γ δ α β : ℝ) :
    rowLikelihood γ δ α β ![true, false, true] = rowCountLikelihood γ δ α β 3 2 := by
  rw [rowLikelihood_eq_rowCountLikelihood (by norm_num)]
  rfl

/-- In the error-free model, a row of three genes with two ones has probability
`γ (2/3) δ (1 - δ)`. -/
example (γ δ : ℝ) : rowCountLikelihood γ δ 0 0 3 2 = γ * (2 / 3) * δ * (1 - δ) := by
  rw [rowCountLikelihood_errorFree γ δ (by norm_num)]
  norm_num

/-- In the error-free model the rows of zeros have probability `1 - γ`. -/
example : rowCountLikelihood (3 / 10) (1 / 5) 0 0 4 0 = 7 / 10 := by
  rw [rowCountLikelihood_errorFree_zero]
  norm_num

/-- Error-free normalization for two genes, `C(2,1) (1/2) (1 - δ) + C(2,2) δ = (1 - δ) + δ = 1`,
here with `δ = 1/3`. -/
example : ∑ k ∈ Icc 1 2, ((2 : ℕ).choose k : ℝ) * ((k / 2) * (1 / 3 : ℝ) ^ (k - 1) *
    (1 - 1 / 3) ^ (2 - k)) = 1 := by
  rw [show Icc 1 2 = {1, 2} by decide]
  norm_num

/-! ### Error-free maximum likelihood -/

/-- Row counts of three genes: two empty rows, one row with one 1, one row with two 1s. -/
def counts : ℕ → ℕ := fun k => [2, 1, 1, 0].getD k 0

private theorem Icc_one_three : Icc 1 3 = {1, 2, 3} := by decide

example : coverageMLE 3 counts = 1 / 2 := by
  norm_num [coverageMLE, Icc_one_three, sum_range_succ, counts]

/-- The coverage estimate is the source's `1 - c₀ / N`. -/
example : coverageMLE 3 counts = 1 - (counts 0 : ℝ) / ∑ k ∈ range 4, (counts k : ℝ) := by
  norm_num [coverageMLE, Icc_one_three, sum_range_succ, counts]

example : impurityMLE 3 counts = 1 / 4 := by
  norm_num [impurityMLE, Icc_one_three, counts]

/-- The likelihood at the estimates `(1/2, 1/4)` is `(1/2)² (1/2 · 1/3 · (3/4)²) (1/2 · 2/3 · 1/4 ·
3/4) = 3/2048`. -/
example : countLikelihood (1 / 2) (1 / 4) 0 0 3 counts = 3 / 2048 := by
  norm_num [countLikelihood, sum_range_succ, prod_range_succ, counts, rowCountLikelihood,
    nonExclusiveObservedProb]

/-- A suboptimal pair `(1/3, 1/2)` has the smaller likelihood `1/1458 < 3/2048`. -/
example : countLikelihood (1 / 3) (1 / 2) 0 0 3 counts = 1 / 1458 := by
  norm_num [countLikelihood, prod_range_succ, counts, rowCountLikelihood,
    nonExclusiveObservedProb]

/-- The maximum likelihood theorem applied to the suboptimal pair `(1/3, 1/2)`. -/
example : countLikelihood (1 / 3) (1 / 2) 0 0 3 counts <
    countLikelihood (coverageMLE 3 counts) (impurityMLE 3 counts) 0 0 3 counts := by
  have hM : 0 < ∑ k ∈ Icc 1 3, counts k := by decide
  have himp : impurityMLE 3 counts = 1 / 4 := by norm_num [impurityMLE, Icc_one_three, counts]
  have hcov : coverageMLE 3 counts = 1 / 2 := by
    norm_num [coverageMLE, Icc_one_three, sum_range_succ, counts]
  refine (errorFree_mle (by norm_num) counts hM (by rw [himp]; norm_num)).2.2.2 (1 / 3)
    ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  rw [hcov, himp]
  norm_num

/-- Some nonempty row of `counts` has fewer than three ones, so `δ̂ < 1`. -/
example : impurityMLE 3 counts < 1 :=
  (impurityMLE_lt_one_iff (by norm_num) counts (by decide)).2 ⟨1, by decide, by decide⟩

/-! ### The unattained impurity supremum -/

/-- Row counts of two genes: one empty row and one full row. -/
def fullCounts : ℕ → ℕ := fun k => [1, 0, 1].getD k 0

example : impurityMLE 2 fullCounts = 1 ∧
    IsLUB {L | ∃ γ ∈ Set.Icc (0 : ℝ) 1, ∃ δ ∈ Set.Ico (0 : ℝ) 1,
      countLikelihood γ δ 0 0 2 fullCounts = L}
      (countLikelihood (coverageMLE 2 fullCounts) 1 0 0 2 fullCounts) := by
  obtain ⟨h1, h2, -⟩ := errorFree_supremum_not_attained (n := 2) (by norm_num) fullCounts
    (by decide) (by decide)
  exact ⟨h1, h2⟩

/-- The likelihood `(1 - γ) γ δ` increases towards its supremum `1/4` at `(1/2, 1)`: at
`δ = 9/10` it is `9/40`, at `δ = 99/100` it is `99/400`. -/
example : countLikelihood (1 / 2) (9 / 10) 0 0 2 fullCounts = 9 / 40 ∧
    countLikelihood (1 / 2) (99 / 100) 0 0 2 fullCounts = 99 / 400 ∧
    countLikelihood (coverageMLE 2 fullCounts) 1 0 0 2 fullCounts = 1 / 4 := by
  have hcov : coverageMLE 2 fullCounts = 1 / 2 := by
    norm_num [coverageMLE, show Icc 1 2 = {1, 2} by decide, sum_range_succ, fullCounts]
  rw [hcov]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [countLikelihood, prod_range_succ, fullCounts,
    rowCountLikelihood, nonExclusiveObservedProb]

/-- No `δ < 1` attains the supremum: at `γ = 1/2`, `δ = 99/100` the likelihood is still below
`1/4`. -/
example : countLikelihood (1 / 2) (99 / 100) 0 0 2 fullCounts <
    countLikelihood (coverageMLE 2 fullCounts) 1 0 0 2 fullCounts :=
  (errorFree_supremum_not_attained (n := 2) (by norm_num) fullCounts (by decide)
    (by decide)).2.2 (1 / 2) ⟨by norm_num, by norm_num⟩ (99 / 100) ⟨by norm_num, by norm_num⟩

/-! ### The independence model -/

/-- Two patients and two genes: gene `0` altered in both, gene `1` in the second only. -/
def data : Fin 2 → Fin 2 → Bool := ![![true, false], ![true, true]]

private theorem freq_zero : alterationFrequency data 0 = 2 := by decide

private theorem freq_one : alterationFrequency data 1 = 1 := by decide

/-- The row counts of `data`: no empty row, one row with one 1 and one row with two 1s. -/
private theorem rowCounts_data :
    rowCounts data 0 = 0 ∧ rowCounts data 1 = 1 ∧ rowCounts data 2 = 1 := by
  decide

example : indepMLE data 0 = 1 ∧ indepMLE data 1 = 1 / 2 := by
  refine ⟨?_, ?_⟩ <;> norm_num [indepMLE, freq_zero, freq_one]

/-- The independence likelihood at `q̂ = (1, 1/2)` is `1/4`; at `q = (1/2, 1/2)` it is `1/16`. -/
example : indepDataLikelihood ![1, 1 / 2] data = 1 / 4 ∧
    indepDataLikelihood ![1 / 2, 1 / 2] data = 1 / 16 := by
  refine ⟨?_, ?_⟩ <;> norm_num [indepDataLikelihood, indepRowLikelihood, data, Fin.prod_univ_two]

example : indepDataLikelihood ![1 / 2, 1 / 2] data < indepDataLikelihood (indepMLE data) data := by
  refine (indep_mle (by norm_num) data).2 _ (fun g => ?_) ?_
  · fin_cases g <;> norm_num
  · intro h
    have h1 := congrFun h 0
    norm_num [indepMLE, freq_zero] at h1

/-! ### Vuong's statistic -/

private theorem stdDev_one_three : stdDev ![(1 : ℝ), 3] = 1 := by
  norm_num [stdDev, Fin.sum_univ_two]

private theorem stdDev_neg : stdDev ![(-1 : ℝ), -3] = 1 := by
  norm_num [stdDev, Fin.sum_univ_two]

/-- With equal parameter counts, ratios `(1, 3)` of positive sum give a positive statistic. -/
example : 0 < vuongStatistic ![(1 : ℝ), 3] 4 4 := by
  rw [vuongStatistic_pos_iff (by norm_num) _ (by rw [stdDev_one_three]; norm_num)]
  norm_num [Fin.sum_univ_two]

/-- Ratios `(-1, -3)` of negative sum give a negative statistic. -/
example : vuongStatistic ![(-1 : ℝ), -3] 4 4 < 0 := by
  have h := vuongStatistic_pos_iff (m := 2) (by norm_num) ![(-1 : ℝ), -3]
    (by rw [stdDev_neg]; norm_num) 4 4
  have h' : ¬ 0 < vuongStatistic ![(-1 : ℝ), -3] 4 4 := by
    rw [h]
    norm_num [Fin.sum_univ_two]
  have hne : vuongStatistic ![(-1 : ℝ), -3] 4 4 ≠ 0 := by
    norm_num [vuongStatistic, stdDev_neg, Fin.sum_univ_two]
  exact lt_of_le_of_ne (not_lt.mp h') hne

/-- The value `4 / √2 - (log 2 / 2) (4 - 6) = 2 √2 + log 2`: the correction favours the model with
fewer parameters. -/
example : vuongStatistic ![(1 : ℝ), 3] 4 6 = 4 / √2 + Real.log 2 := by
  norm_num [vuongStatistic, stdDev_one_three, Fin.sum_univ_two]

/-- The error-free estimates of `data` are `γ̂ = 1` and `δ̂ = 1/2`. -/
example : coverageMLE 2 (rowCounts data) = 1 ∧ impurityMLE 2 (rowCounts data) = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := rowCounts_data
  have hI : Icc 1 2 = {1, 2} := by decide
  constructor
  · norm_num [coverageMLE, hI, sum_range_succ, h0, h1, h2]
  · norm_num [impurityMLE, hI, h1, h2]

/-- The test statistic of `data` at the error-free estimates `(γ, δ, α, β) = (1, 1/2, 0, 0)` and
the independence estimates `q̂ = (1, 1/2)`. The rows have probabilities `p₁ = 1/4` and
`p₂ = 1/2` under the first model and `1/2`, `1/2` under the second, so the log-likelihood ratios
are `(-log 2, 0)`, with standard deviation `log 2 / 2`, and
`V = -log 2 / (√2 (log 2 / 2)) - (log 2 / 2) (4 - 2) = -√2 - log 2`. -/
example : meTestStatistic 1 (1 / 2) 0 0 (indepMLE data) data = -√2 - Real.log 2 := by
  have q0 : indepMLE data 0 = 1 := by norm_num [indepMLE, freq_zero]
  have q1 : indepMLE data 1 = 1 / 2 := by norm_num [indepMLE, freq_one]
  have p0 : rowLikelihood 1 (1 / 2) 0 0 (data 0) = (1 / 2) ^ 2 := by
    rw [rowLikelihood_eq_rowCountLikelihood (by norm_num),
      show alterationCount (data 0) = 1 by decide]
    norm_num [rowCountLikelihood, nonExclusiveObservedProb]
  have p1 : rowLikelihood 1 (1 / 2) 0 0 (data 1) = 1 / 2 := by
    rw [rowLikelihood_eq_rowCountLikelihood (by norm_num),
      show alterationCount (data 1) = 2 by decide]
    norm_num [rowCountLikelihood, nonExclusiveObservedProb]
  have i0 : indepRowLikelihood (indepMLE data) (data 0) = 1 / 2 := by
    rw [indepRowLikelihood, Fin.prod_univ_two, q0, q1]
    norm_num [data]
  have i1 : indepRowLikelihood (indepMLE data) (data 1) = 1 / 2 := by
    rw [indepRowLikelihood, Fin.prod_univ_two, q0, q1]
    norm_num [data]
  have h0 : logLikelihoodRatio 1 (1 / 2) 0 0 (indepMLE data) (data 0) = -Real.log 2 := by
    rw [logLikelihoodRatio, p0, i0, Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  have h1 : logLikelihoodRatio 1 (1 / 2) 0 0 (indepMLE data) (data 1) = 0 := by
    rw [logLikelihoodRatio, p1, i1, sub_self]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hσ : stdDev (fun i => logLikelihoodRatio 1 (1 / 2) 0 0 (indepMLE data) (data i)) =
      Real.log 2 / 2 := by
    conv_rhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.log 2 / 2)]
    simp only [stdDev, Fin.sum_univ_two, h0, h1, Nat.cast_ofNat]
    congr 1
    ring
  have hdiv : -Real.log 2 / (√2 * (Real.log 2 / 2)) = -√2 := by
    rw [div_eq_iff (by positivity)]
    linear_combination (Real.log 2 / 2) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [meTestStatistic, vuongStatistic, hσ, Fin.sum_univ_two, h0, h1, add_zero,
    Nat.cast_ofNat, hdiv]
  ring

end DomainsTest.Biology.CancerGenomics.MutualExclusivity
