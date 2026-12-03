/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.LogNormalDispersionShrinkage
import MathlibExt.Probability.Statistics.TwoGroupsTesting

/-!
# Tests for log-normal shrinkage of negative binomial dispersion

Concrete values of the dispersion form of the negative binomial law, its departure from the
Poisson variance, the plug-in means with and without normalizing factors, the all-zero case where
the estimate is the prior mode `exp (m₀ - τ²)` and not the median `exp m₀`, existence of the
estimate on nonzero data, the floor of `τ̂²`, the Wald variance with and without normalization,
the division convention of the Wald statistic, and the reuse of the local false discovery rate.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

namespace DomainsTest.Biology.Omics.LogNormalDispersionShrinkage

open Domains.Biology.Omics.LogNormalDispersionShrinkage

/-! ### The dispersion form -/

/-- Dispersion `1`, mean `1`: `P(Y = 1) = Γ(2) / (Γ(1) 1!) · (1/2) · (1/2) = 1/4`. -/
example : negBinomialReal (1 : ℝ)⁻¹ 1 1 = 1 / 4 := by
  have h2 : Real.Gamma 2 = 1 := by simp
  rw [negBinomialReal_inv_eq_gamma one_pos zero_le_one]
  norm_num [h2]

/-- Dispersion `1`, mean `1`: `P(Y = 0) = 1/2`. -/
example : negBinomialReal (1 : ℝ)⁻¹ 1 0 = 1 / 2 := by
  rw [negBinomialReal_inv_eq_gamma one_pos zero_le_one]
  norm_num

/-- Dispersion `1/2`, mean `2`: variance `2 + (1/2) · 4 = 4`, twice the Poisson variance `2`. -/
example : ∑' k : ℕ, (k : ℝ) ^ 2 * negBinomialReal (1 / 2 : ℝ)⁻¹ 2 k -
    (∑' k : ℕ, (k : ℝ) * negBinomialReal (1 / 2 : ℝ)⁻¹ 2 k) ^ 2 = 4 := by
  rw [variance_negBinomialReal_inv (by norm_num) (by norm_num)]
  norm_num

/-- The Gamma law with mean `3` and dispersion `1/4` has squared coefficient of variation `1/4`. -/
example : (∫ x, x ^ 2 ∂gammaMeasure (1 / 4 : ℝ)⁻¹ ((1 / 4) * 3)⁻¹ -
    (∫ x, x ∂gammaMeasure (1 / 4 : ℝ)⁻¹ ((1 / 4) * 3)⁻¹) ^ 2) /
      (∫ x, x ∂gammaMeasure (1 / 4 : ℝ)⁻¹ ((1 / 4) * 3)⁻¹) ^ 2 = 1 / 4 :=
  gammaMeanDispersion_sqCV (by norm_num) (by norm_num)

/-- Exposure `2` doubles the marginal mean: Gamma mean `3`, dispersion `1/4`, `NB(4, 6)`. -/
example (y : ℕ) :
    MathlibExt.Biology.Omics.HierarchicalCount.marginalLik (1 / 4 : ℝ)⁻¹ ((1 / 4) * 3)⁻¹ 2 y =
      negBinomialReal (1 / 4 : ℝ)⁻¹ 6 y := by
  rw [marginalLik_meanDispersion (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- `E[(Y² - Y) / s²] = μ² (φ + 1)`: mean `μ = 3`, exposure `2`, dispersion `1/4` give `45/4`. -/
example : HasSum (fun k : ℕ => ((k : ℝ) ^ 2 - k) / 2 ^ 2 * negBinomialReal (1 / 4 : ℝ)⁻¹ (3 * 2) k)
    (45 / 4) := by
  have h := hasSum_crudeZ (φ := 1 / 4) (μ := 3) (s := 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-! ### The posterior kernel -/

/-- The constant of Eq. (4.1) cancels from comparisons of two dispersions. -/
example {m₀ : ℝ} {τ2 : ℝ≥0} (hτ : τ2 ≠ 0) {n : ℕ} {y : Fin n → ℕ} {ν : Fin n → ℝ}
    (hν : ∀ i, 0 < ν i) {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) :
    logPosteriorKernel m₀ τ2 y ν φ - logPosteriorKernel m₀ τ2 y ν ψ =
      dispersionObjective m₀ τ2 y ν φ - dispersionObjective m₀ τ2 y ν ψ := by
  have h0 : ∀ i, 0 ≤ ν i := fun i => (hν i).le
  have h1 : ∀ i, ν i = 0 → y i = 0 := fun i h => absurd h (hν i).ne'
  rw [logPosteriorKernel_eq hτ h0 h1 hφ, logPosteriorKernel_eq hτ h0 h1 hψ]
  ring

/-- With no samples the objective is the log-normal log-density up to a constant: the
`-log φ` term is present. -/
example (m₀ : ℝ) (τ2 : ℝ≥0) (φ : ℝ) :
    dispersionObjective m₀ τ2 (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 φ =
      -(log φ - m₀) ^ 2 / (2 * τ2) - log φ := by
  simp [dispersionObjective, neg_div]

/-! ### Plug-in means -/

/-- One group, counts `2, 4`, normalizing factors `1, 2`: `μ̂ = (2/1 + 4/2) / 2 = 2`. -/
example : groupMeanHat ![2, 4] ![1, 2] (fun _ : Fin 2 => ()) () = 2 := by
  simp [groupMeanHat, groupSize, Fin.sum_univ_two]
  norm_num

/-- Then `ν̂₂ = 2 · 2 = 4`. -/
example : nuHat ![2, 4] ![1, 2] (fun _ : Fin 2 => ()) 1 = 4 := by
  simp [nuHat, groupMeanHat, groupSize, Fin.sum_univ_two]
  norm_num

example (y : Fin 3 → ℕ) (h : nuHat y (fun _ => 1) (fun _ => ()) 2 = 0) : y 2 = 0 :=
  nuHat_eq_zero_imp y (fun _ => one_pos) _ 2 h

/-! ### The estimate -/

/-- All counts zero, `m₀ = 0`, `τ² = 1`: the estimate is `exp (-1)`. -/
example : IsDispersionShrinkageEstimate 0 1 (fun _ : Fin 3 => 0) (fun _ => 0) (exp (-1)) := by
  rw [isDispersionShrinkageEstimate_zero_iff one_ne_zero (fun _ => rfl) (fun _ => rfl)]
  norm_num

/-- **Jacobian check.** In the same case the prior median `exp 0 = 1` is not the estimate:
dropping the log-Jacobian term would wrongly give it. -/
example : ¬ IsDispersionShrinkageEstimate 0 1 (fun _ : Fin 3 => 0) (fun _ => 0) 1 := by
  rw [isDispersionShrinkageEstimate_zero_iff one_ne_zero (fun _ => rfl) (fun _ => rfl)]
  intro h
  have : exp (0 - ((1 : ℝ≥0) : ℝ)) < 1 := by norm_num
  linarith

/-- The plug-in means of all-zero counts are zero, so the estimate is again the prior mode. -/
example (s : Fin 4 → ℝ) (k : Fin 4 → Bool) (m₀ : ℝ) {τ2 : ℝ≥0} (hτ : τ2 ≠ 0) :
    IsDispersionShrinkageEstimate m₀ τ2 (fun _ => 0) (nuHat (fun _ => 0) s k) (exp (m₀ - τ2)) :=
  (isDispersionShrinkageEstimate_zero_iff hτ (fun _ => rfl)
    (nuHat_of_zero (fun _ => rfl) s k)).2 rfl

/-- A nonpositive dispersion is never an estimate. -/
example (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin 2 → ℕ) (ν : Fin 2 → ℝ) :
    ¬ IsDispersionShrinkageEstimate m₀ τ2 y ν 0 := fun h => lt_irrefl _ h.1

/-- Nonzero data: counts `3, 0` with plug-in means from normalizing factors `1, 2` in one group
have an estimate. -/
example : ∃ φ, IsDispersionShrinkageEstimate (-1.72) 1 ![3, 0]
    (nuHat ![3, 0] ![1, 2] fun _ => ()) φ :=
  exists_isDispersionShrinkageEstimate _ one_ne_zero
    (nuHat_nonneg _ (by simp [Fin.forall_fin_two]) _)
    (nuHat_eq_zero_imp _ (by simp [Fin.forall_fin_two]) _)

/-- The estimate is a mode of likelihood times prior density. -/
example {m₀ : ℝ} {τ2 : ℝ≥0} (hτ : τ2 ≠ 0) {y : Fin 2 → ℕ} {ν : Fin 2 → ℝ} (hν : ∀ i, 0 < ν i)
    {φ : ℝ} (h : IsDispersionShrinkageEstimate m₀ τ2 y ν φ) (ψ : ℝ) :
    nbLikelihood y ν ψ * logNormalPDFReal m₀ τ2 ψ ≤
      nbLikelihood y ν φ * logNormalPDFReal m₀ τ2 φ :=
  ((isDispersionShrinkageEstimate_iff_posterior_mode hτ (fun i => (hν i).le)
    (fun i h => absurd h (hν i).ne')).1 h).2 ψ

/-! ### Hyperparameters -/

/-- The floor is active: `(1.349 / 1.349)² - 2 < 0.01`, so `τ̂² = 0.01`. -/
example : tauSqHat 1.349 2 0.01 = 0.01 := by
  norm_num [tauSqHat]

/-- The floor is inactive: `(2.698 / 1.349)² - 1 = 3`. -/
example : tauSqHat 2.698 1 0.01 = 3 := by
  norm_num [tauSqHat]

/-- The moment equation at true group means `1, 1, 2` and dispersion `0.3`. -/
example : (∑ i, (![1, 1, 2] : Fin 3 → ℝ) i ^ 2 * (0.3 + 1)) /
    (∑ i, (![1, 1, 2] : Fin 3 → ℝ) i ^ 2) - 1 = 0.3 :=
  crudeDispersion_moment_equation _ (by norm_num [Fin.sum_univ_three]) _

/-- The crude dispersion of counts `1, 3` in one group with unit factors:
`z = (0, 6)`, `μ̂ = 2`, `φ̂ = 6 / 8 - 1 = -1/4`, a negative value whose logarithm is undefined. -/
example : crudeDispersion ![1, 3] ![1, 1] (fun _ : Fin 2 => ()) = -1 / 4 := by
  simp [crudeDispersion, crudeZ, groupMeanHat, groupSize, Fin.sum_univ_two]
  norm_num

/-! ### The Wald statistic -/

/-- Unit factors, `n = 4`, `μ̂ = 2`, `φ̃ = 1/2`: `σ̂² = (2 + (1/2) · 4) / 4 = 1`. -/
example : waldVarHat (fun _ : Fin 4 => (1 : ℝ)) (fun _ => ()) () 2 (1 / 2) = 1 := by
  rw [waldVarHat_of_unit _ _ (fun _ => rfl) (by simp [groupSize])]
  simp [groupSize]
  norm_num

/-- Factors `1, 2`, `μ̂ = 2`, `φ̃ = 1/2`: `σ̂² = (2 (1 + 1/2) + 2 · 4 · 1/2) / 4 = 7/4`, not the
unit-factor value `(2 + 2) / 2 = 2`. -/
example : waldVarHat ![1, 2] (fun _ : Fin 2 => ()) () 2 (1 / 2) = 7 / 4 := by
  simp [waldVarHat, groupSize, Fin.sum_univ_two]
  norm_num

/-- Equal group means give `t = 0`. -/
example (μ v₁ v₂ : ℝ) : waldStat μ μ v₁ v₂ = 0 := by simp [waldStat]

/-- Swapping the groups flips the sign. -/
example : waldStat 3 1 1 3 = -waldStat 1 3 3 1 := waldStat_swap 1 3 3 1

/-- With zero variances the source's ratio is undefined; Lean's division by zero gives `t = 0`
even for unequal means. -/
example : waldStat 1 0 0 0 = 0 := by simp [waldStat]

/-- The local false discovery rate of a Wald statistic under any two-groups model lies in
`[0, 1]`. -/
example (M : MathlibExt.Probability.Statistics.TwoGroupsTesting.TwoGroupsModel)
    (μ₁ μ₂ v₁ v₂ : ℝ) :
    0 ≤ M.localFdr (waldStat μ₁ μ₂ v₁ v₂) ∧ M.localFdr (waldStat μ₁ μ₂ v₁ v₂) ≤ 1 :=
  ⟨M.localFdr_nonneg _, M.localFdr_le_one _⟩

/-! ### Axioms -/

#print axioms negBinomialReal_inv_eq_gamma
#print axioms variance_negBinomialReal_inv
#print axioms gammaMeanDispersion_sqCV
#print axioms marginalLik_meanDispersion
#print axioms logPosteriorKernel_eq
#print axioms unnormalizedPosterior_eq_withDensity
#print axioms isDispersionShrinkageEstimate_iff_posterior_mode
#print axioms exists_isDispersionShrinkageEstimate
#print axioms isDispersionShrinkageEstimate_zero_iff
#print axioms nuHat_eq_zero_imp
#print axioms hasSum_crudeZ
#print axioms crudeDispersion_moment_equation
#print axioms waldVarHat_eq_sum_variance
#print axioms waldVarHat_of_unit
#print axioms waldStat_swap

end DomainsTest.Biology.Omics.LogNormalDispersionShrinkage
