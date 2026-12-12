/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LineageGrowth

/-!
# Tests for the mutation-additive multinomial logistic model of lineage growth

Three lineages carry nested sets of two substitutions with effects `1` and `2`, so their
lineage-level growth rates are `0`, `1` and `3`. One region `θ` has equal intercepts and the
region-specific growth rates `0`, `1`, `2`, which deviate from the lineage-level rates; a second
region `θ'` has the lineage-level rates as its growth rates. The tests check the additive growth
rates and relative fitness, the equal shares at time zero, the affine log ratio, the pairwise
logistic reduction, the cancellation of shared trends, the multinomial masses, the likelihood of
an empty sample and the shrinkage term of the hierarchy.
-/

namespace DomainsTest.Biology.Epidemiology.LineageGrowth

open Domains.Biology.Epidemiology.LineageGrowth

/-- Substitution content of three lineages: none, the first, both. -/
def X : Fin 3 → Fin 2 → Bool := ![![false, false], ![true, false], ![true, true]]

/-- Effects of the two substitutions. -/
def β : Fin 2 → ℝ := ![1, 2]

/-- One region, equal intercepts, growth rates `0`, `1`, `2`. -/
def θ : Params Unit (Fin 3) (Fin 2) where
  intercept _ _ := 0
  growth _ c := (c : ℝ)
  effect := β

theorem lineageGrowth_values :
    lineageGrowth X β 0 = 0 ∧ lineageGrowth X β 1 = 1 ∧ lineageGrowth X β 2 = 3 := by
  simp [lineageGrowth, mutationGrowth, X, β, Fin.sum_univ_two]
  norm_num

theorem relativeFitness_two_zero : relativeFitness X β 2 0 = 3 := by
  simp [relativeFitness, lineageGrowth, mutationGrowth, X, β, Fin.sum_univ_two]
  norm_num

/-- Adding the second substitution to the lineage with only the first raises the growth rate by
its effect `2`, as for the third lineage. -/
theorem second_substitution_effect :
    mutationGrowth (Function.update (X 1) 1 true) β = mutationGrowth (X 1) β + 2 := by
  have h := mutationGrowth_update_true (X 1) β 1 (by simp [X])
  simpa [β] using h

theorem share_at_zero (c : Fin 3) : θ.share () 0 c = 1 / 3 := by
  simp [Params.share, Params.score, θ, Real.softmax]

theorem log_ratio (t : ℝ) :
    Real.log (θ.share () t 2 / θ.share () t 0) = 2 * t := by
  rw [θ.log_share_div_share () t 2 0]
  simp [θ]

theorem pairwise_logistic (t : ℝ) :
    θ.share () t 1 / (θ.share () t 1 + θ.share () t 0) = Real.sigmoid t := by
  rw [θ.share_div_add_share () t 1 0]
  simp [θ]

/-- The empty sample has probability one, whatever the shares. -/
theorem empty_sample (t : ℝ) :
    (θ.observationLaw () t 0) 0 = 1 := by
  rw [θ.observationLaw_apply]
  have h := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) (0 : Fin 3 → ℕ)
  have h1 : Nat.multinomial Finset.univ (0 : Fin 3 → ℕ) = 1 := by simpa using h
  simp [ProbabilityTheory.multinomialReal, h1]

theorem relativeFitness_eq_sum_one_zero : relativeFitness X β 1 0 = 1 := by
  rw [relativeFitness_eq_sum]
  simp [X, β, Fin.sum_univ_two]

theorem predictedGrowth_both : predictedGrowth ![true, true] β = 3 := by
  simp [predictedGrowth, mutationGrowth, β, Fin.sum_univ_two]
  norm_num

/-- A positive common factor and a common additive score term cancel from the shares. -/
theorem trend_cancels (t g : ℝ) :
    Real.softmax (fun c' => θ.score () t c' + g) 1 = θ.share () t 1 ∧
      Real.exp (θ.score () t 1) * 2 / ∑ c', Real.exp (θ.score () t c') * 2 = θ.share () t 1 :=
  ⟨θ.softmax_score_add () t g 1, θ.share_mul_factor () t two_pos 1⟩

/-- Counts that do not add up to the total have probability zero. -/
theorem observation_total_mismatch (t : ℝ) : (θ.observationLaw () t 2) (fun _ => 1) = 0 :=
  θ.observationLaw_apply_of_sum_ne () t (by simp)

/-- A family with one observation without sequenced genomes has log-likelihood zero. -/
theorem logLikelihood_empty_sample (θ₀ : Params Unit (Fin 3) (Fin 2)) (t : ℝ) :
    logLikelihood (⟨fun _ : Fin 1 => (), fun _ => t, fun _ _ => 0⟩ :
      Data (Fin 1) Unit (Fin 3)) θ₀ = 0 := by
  have h := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) (fun _ : Fin 3 => (0 : ℕ))
  have h1 : Nat.multinomial Finset.univ (fun _ : Fin 3 => (0 : ℕ)) = 1 := by simpa using h
  simp [logLikelihood, ProbabilityTheory.multinomialReal, h1]

/-- Region `θ'` has the lineage-level growth rates as its growth rates. -/
def θ' : Params Unit (Fin 3) (Fin 2) where
  intercept _ _ := 0
  growth _ c := lineageGrowth X β c
  effect := β

theorem growthDeviation_zero (c : Fin 3) : θ'.growthDeviation X () c = 0 := by
  simp [Params.growthDeviation, θ']

/-- With deviation zero, the slope of the log ratio in time is the relative fitness. -/
theorem log_ratio_relativeFitness (t : ℝ) :
    Real.log (θ'.share () t 2 / θ'.share () t 0) = relativeFitness X β 2 0 * t := by
  have h := θ'.log_share_div_share_of_growthDeviation_eq_zero X () t 2 0
    (growthDeviation_zero 2) (growthDeviation_zero 0)
  simpa [θ'] using h

/-- The shrinkage term is maximal at `θ'` and not at `θ`, for the Laplace penalty. -/
theorem hierarchical_maximal :
    let ρ := ShrinkagePenalty.laplace 1 one_pos
    hierarchicalLogPrior X ρ θ' =
        Fintype.card Unit * (Fintype.card (Fin 3) * ρ.penalty 0) ∧
      hierarchicalLogPrior X ρ θ ≠
        Fintype.card Unit * (Fintype.card (Fin 3) * ρ.penalty 0) := by
  intro ρ
  refine ⟨(hierarchicalLogPrior_eq_iff X ρ θ').2 fun r c => rfl, fun h => ?_⟩
  have h2 := ((hierarchicalLogPrior_eq_iff X ρ θ).1 h) () 2
  simp [θ, lineageGrowth, mutationGrowth, X, β, Fin.sum_univ_two] at h2

/-- The shrinkage term is bounded by its value at zero deviation, for the Normal penalty. -/
theorem hierarchical_le :
    hierarchicalLogPrior X (ShrinkagePenalty.gaussian 2 two_ne_zero) θ ≤
      Fintype.card Unit * (Fintype.card (Fin 3) * gaussianLogPenalty 2 0) :=
  hierarchicalLogPrior_le X _ θ

/-- Without sequenced genomes, with the Laplace effect prior and a flat remaining prior,
`β` enters the posterior only through the shrinkage term and the effect prior. -/
theorem logPosterior_empty_sample (t : ℝ) :
    logPosterior X (ShrinkagePenalty.laplace 1 one_pos) (fun _ β' => laplaceEffectLogPrior 1 β')
      (⟨fun _ : Fin 1 => (), fun _ => t, fun _ _ => 0⟩ : Data (Fin 1) Unit (Fin 3)) θ' =
      0 + hierarchicalLogPrior X (ShrinkagePenalty.laplace 1 one_pos) θ' +
        laplaceEffectLogPrior 1 β := by
  have := logLikelihood_empty_sample θ' t
  rw [logPosterior, this]
  rfl

theorem gaussian_penalty_lt : gaussianLogPenalty 2 1 < gaussianLogPenalty 2 0 :=
  gaussianLogPenalty_lt two_ne_zero one_ne_zero

end DomainsTest.Biology.Epidemiology.LineageGrowth
