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
growth rates are `0`, `1` and `3`. One region has equal intercepts and the lineage growth
rates `0`, `1`, `2`. The tests check the additive growth rates and relative fitness, the
equal shares at time zero, the affine log ratio, the pairwise logistic reduction and the
multinomial mass of an empty sample.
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

theorem share_pos' (c : Fin 3) (t : ℝ) : 0 < θ.share () t c := θ.share_pos () t c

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

end DomainsTest.Biology.Epidemiology.LineageGrowth
