/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranchingQuasiStationary

/-!
# Two-type tests for the quasi-stationary Laplace expansion

With a uniform mutation transition matrix, unequal Laplace coordinates give a nonzero
linear term. Equal coordinates give the expansion for the total population mass.
-/

open Asymptotics Filter Matrix MeasureTheory Topology
open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
open MathlibExt.Probability.MultitypeFellerDiffusion
open WantedExt.Biology.PopulationGenetics.Diffusion.MultitypeBranchingQuasiStationaryWanted

private noncomputable def transition : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2

private noncomputable def weights : Fin 2 → ℝ := fun _ => 1 / 2

private lemma transition_stochastic : transition ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    norm_num [transition]
  · intro i
    norm_num [transition, Fin.sum_univ_two]

private lemma transition_irreducible : transition.IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos (fun i j => by norm_num [transition])]
  intro i j
  exact ⟨1, Nat.one_pos, by norm_num [transition]⟩

private lemma weights_nonneg (i : Fin 2) : 0 ≤ weights i := by norm_num [weights]

private lemma weights_sum : ∑ i, weights i = 1 := by norm_num [weights, Fin.sum_univ_two]

private lemma weights_stationary : weights ᵥ* transition = weights := by
  funext i
  norm_num [vecMul, dotProduct, transition, weights, Fin.sum_univ_two]

private noncomputable def unequalCoordinates (i : Fin 2) : ℝ := if i = 0 then 1 else 3

-- The off-diagonal terms combine to log(2)/32 + log(4)/48.
example (μ : ℝ → ℝ → Measure (Fin 2 → ℝ))
    (hμ : ∀ θ, 0 < θ →
      SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ transition) weights (μ θ))
    (ζ : ℝ → ℝ)
    (hζ : ∀ θ, 0 < θ →
      Tendsto (fun t => survivalLaplace (μ θ t) unequalCoordinates) atTop (𝓝 (ζ θ))) :
    (fun θ => ζ θ - (3 / 8 - θ * (Real.log 2 / 32 + Real.log 4 / 48))) =o[𝓝[>] 0] fun θ => θ := by
  have hφ (i : Fin 2) : 0 < unequalCoordinates i := by
    fin_cases i <;> norm_num [unequalCoordinates]
  have h := quasiStationaryLaplace_firstOrder transition transition_stochastic
    transition_irreducible weights weights_nonneg weights_sum weights_stationary
    weights weights_nonneg weights_sum μ hμ unequalCoordinates hφ ζ hζ
  have hlead : ∑ i, weights i / (1 + unequalCoordinates i) = 3 / 8 := by
    norm_num [weights, unequalCoordinates, Fin.sum_univ_two]
  have hlinear :
      (∑ i, ∑ j, weights j * transition j i * (1 + unequalCoordinates i) *
        (1 / (1 + unequalCoordinates j) - 1 / (1 + unequalCoordinates i)) ^ 2 *
          (Real.log (1 + unequalCoordinates i) / unequalCoordinates i)) =
        Real.log 2 / 32 + Real.log 4 / 48 := by
    norm_num [weights, transition, unequalCoordinates, Fin.sum_univ_two]
    ring
  rwa [hlead, hlinear] at h

-- Equal positive coordinates measure total mass, so the mutation correction vanishes.
example (μ : ℝ → ℝ → Measure (Fin 2 → ℝ))
    (hμ : ∀ θ, 0 < θ →
      SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ transition) weights (μ θ))
    (ζ : ℝ → ℝ)
    (hζ : ∀ θ, 0 < θ →
      Tendsto (fun t => survivalLaplace (μ θ t) (fun _ => 2)) atTop (𝓝 (ζ θ))) :
    (fun θ => ζ θ - 1 / 3) =o[𝓝[>] 0] fun θ => θ := by
  have h := quasiStationaryLaplace_firstOrder transition transition_stochastic
    transition_irreducible weights weights_nonneg weights_sum weights_stationary
    weights weights_nonneg weights_sum μ hμ (fun _ => 2) (fun _ => by norm_num) ζ hζ
  convert h using 1
  funext θ
  norm_num [weights, Fin.sum_univ_two]
