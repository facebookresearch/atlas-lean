/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.SinglePolicyConcentrability
public import Mathlib.Order.Bounds.Defs

/-!
# Least-bound characterization of single-policy concentrability
-/

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- The single-policy concentrability coefficient is the smallest extended nonnegative
constant bounding every ratio of normalized discounted occupancy to batch-data mass.
Rewards are represented by their means in `[0, 1]`. Extended division gives `0 / 0 = 0`
and positive mass divided by zero equal to `⊤`.

This is Rashidinejad, Zhu, Ma, Jiao and Russell, *Bridging Offline Reinforcement Learning
and Imitation Learning: A Tale of Pessimism*, NeurIPS 2021, Definition 1. Applying this
statement to an optimal deterministic stationary policy gives the coefficient `C⋆`. -/
public theorem_wanted singlePolicyConcentrability_isLeast {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (_hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (π : S → A) (ρ : PMF S) (μ : PMF (S × A)) :
    IsLeast {C : ℝ≥0∞ | ∀ p : S × A,
      ENNReal.ofReal (occupancy M γ hM hγ0 hγ1 (detPolicy π)
        (isRowStochastic_detPolicy π) (fun s => (ρ s).toReal) p) / μ p ≤ C}
      (singlePolicyConcentrability M γ hM hγ0 hγ1 π ρ μ)

end Cslib.Algorithms.Lean.MarkovDecision
