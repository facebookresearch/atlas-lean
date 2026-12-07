/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Demography.LifetimeReproductiveOutputFiniteHorizon
import all DomainsTest.Biology.Demography.LifetimeReproductiveOutput

/-!
# Tests for the finite-horizon moment recursions for reproductive output

The one-living-state reward process of `DomainsTest.Biology.Demography.LifetimeReproductiveOutput`:
an individual dies at its first transition and collects the reward `2` on it. With one transition
to go, the recursion gives the mean `ρ₁(1) = (P ∘ R₁)ᵀ 1 = 2` at the living state, and as the
horizon grows the second moments converge to the lifetime second moment `4`.
-/

namespace DomainsTest.Biology.Demography.LifetimeReproductiveOutputFiniteHorizon

open MeasureTheory Filter Topology Domains.Biology.Demography.LifetimeReproductiveOutput
  Domains.Biology.Demography.LifetimeReproductiveOutputFiniteHorizon
open DomainsTest.Biology.Demography.LifetimeReproductiveOutput (P q μ isRewardProcess colStochastic
  spectralRadius_lt lifetimeMoments_eq)

-- The recursion's mean over one transition is the reward `2`,
example : finiteHorizonMoments μ 1 1 (Sum.inl 0) = 2 := by
  have h := finite_horizon_moment_recursions 1 1 one_pos one_pos 0 1 colStochastic
    spectralRadius_lt q μ isRewardProcess
  dsimp only at h
  have h1 := congrFun (h.2.2.2.1 0) (Sum.inl 0)
  rw [h1, h.2.1 1 le_rfl]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.hadamard_apply, rewardMoments,
    DomainsTest.Biology.Demography.LifetimeReproductiveOutput.q, integral_dirac]

-- and the second moments converge to the lifetime second moment `4`.
example : Tendsto (fun t => finiteHorizonMoments μ 2 t (Sum.inl 0)) atTop (𝓝 4) := by
  have h := finite_horizon_moment_recursions 1 1 one_pos one_pos 0 1 colStochastic
    spectralRadius_lt q μ isRewardProcess
  dsimp only at h
  have hlim := (continuous_apply (Sum.inl 0)).continuousAt.tendsto.comp (h.2.2.2.2.2.2.1 2)
  simp only [Function.comp_def, Sum.elim_inl, lifetimeMoments_eq] at hlim
  norm_num at hlim
  exact hlim

end DomainsTest.Biology.Demography.LifetimeReproductiveOutputFiniteHorizon
