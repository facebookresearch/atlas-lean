/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.TwoTwoEstimators

/-! # Exact checks for the Two-Two estimators and probabilities -/

open Domains.Biology.PopulationGenetics.PairedSample

noncomputable section

private theorem univ_pattern : (Finset.univ : Finset Pattern) =
    {.p10, .p01, .p20, .p02, .p11, .p21, .p12} := rfl

private def counts : Pattern → ℕ
  | .p10 => 10 | .p01 => 7 | .p20 => 4 | .p02 => 6 | .p11 => 2 | .p21 => 3 | .p12 => 5

-- The estimators at fixed counts among 100 sites, with the denominators
-- `2m₂,₁ + m₁,₁ = 8`, `2m₁,₂ + m₁,₁ = 12`, `2m₂,₁ − m₁,₁ = 4` and `2m₁,₂ − m₁,₁ = 8`.
example : TwoTwoParams.ofCounts counts 100 =
    ⟨1 / 2, 1 / 3, 9 / 50, -7 / 100, 3 / 50, -11 / 200, 11 / 400⟩ := by
  simp only [TwoTwoParams.ofCounts, counts, TwoTwoParams.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

-- Their probabilities reproduce the observed frequencies in all seven configurations.
example (p : Pattern) : (TwoTwoParams.ofCounts counts 100).prob p = counts p / 100 := by
  cases p <;> norm_num [TwoTwoParams.prob, TwoTwoParams.ofCounts, counts]

-- The configuration probabilities at a point of the parameter space.
example : (⟨1 / 2, 1 / 3, 6, 1, 1 / 4, 2, 1 / 2⟩ : TwoTwoParams).prob .p10 = 5 / 4 + 11 / 3 := by
  norm_num [TwoTwoParams.prob]

example (q : TwoTwoParams) : q.prob .p11 = 2 * q.α₁ * q.α₂ * q.θ / 3 := rfl

-- Exchanging the populations exchanges the corresponding probabilities.
example (q : TwoTwoParams) (p : Pattern) :
    (⟨q.α₂, q.α₁, q.θ, q.T₂, q.V₂, q.T₁, q.V₁⟩ : TwoTwoParams).prob p.swap = q.prob p := by
  cases p <;> simp only [Pattern.swap, TwoTwoParams.prob] <;> ring

-- The rate-scaled parameters.
example : TwoTwoParams.scaled 2 (1 / 2) (1 / 3) 5 7 11 13 17 =
    ⟨1 / 2, 1 / 3, 10, 14, 22, 26, 34⟩ := by
  norm_num [TwoTwoParams.scaled]

-- The scaled parameters make every probability homogeneous of degree one in the rate.
example (μ a b N t ν s κ : ℝ) (p : Pattern) :
    (TwoTwoParams.scaled μ a b N t ν s κ).prob p =
      μ * (TwoTwoParams.scaled 1 a b N t ν s κ).prob p := by
  cases p <;> simp only [TwoTwoParams.scaled, TwoTwoParams.prob] <;> ring

-- The zero parameter vector has probabilities forming a probability vector.
example : (⟨0, 0, 0, 0, 0, 0, 0⟩ : TwoTwoParams).IsProbabilityVector := by
  refine ⟨fun p => ?_, ?_⟩
  · cases p <;> norm_num [TwoTwoParams.prob]
  · simp [TwoTwoParams.prob, univ_pattern]

-- A survival probability above one can give a negative probability.
example : ¬ (⟨2, 0, 0, 0, 1, 0, 0⟩ : TwoTwoParams).IsProbabilityVector := by
  intro h
  have := h.1 .p10
  norm_num [TwoTwoParams.prob] at this

-- The composite likelihood of zero sites is one.
example (q : TwoTwoParams) : twoTwoCompositeLikelihood (fun _ => 0) 0 q = 1 := by
  simp [twoTwoCompositeLikelihood]

-- Residual sites contribute the probability of the two monomorphic configurations.
example : twoTwoCompositeLikelihood (fun _ => 0) 2 ⟨0, 0, 0, 0, 0, 0, 0⟩ = 1 := by
  simp [twoTwoCompositeLikelihood, TwoTwoParams.prob, univ_pattern]

-- A site in a configuration of probability zero makes the likelihood zero.
example : twoTwoCompositeLikelihood counts 100 ⟨0, 0, 0, 0, 0, 0, 0⟩ = 0 := by
  unfold twoTwoCompositeLikelihood
  rw [Finset.prod_eq_zero (Finset.mem_univ Pattern.p10) (by simp [TwoTwoParams.prob, counts])]
  simp

-- Divergence time in years.
example : twoTwoYears 30 (1 / 100) (1 / 8) = 375 := by
  norm_num [twoTwoYears]
