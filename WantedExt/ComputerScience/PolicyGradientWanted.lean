/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy

/-- **Policy gradient theorem.** For a finite stochastic MDP with discount `0 ≤ γ < 1`
and initial probability distribution `μ`, a stationary policy class differentiable on an
open parameter set has value gradient equal to `(1 - γ)⁻¹` times the normalized discounted
occupancy-weighted sum of action values times policy-probability gradients. If every action
probability is positive on the parameter set, the gradient also equals the occupancy- and
policy-weighted expectation of the action value times the log-probability gradient.

The parameter space is a real Hilbert space, including finite-dimensional Euclidean parameter
spaces. `HasGradientAt` asserts both existence and the stated value of the gradient.
`occupancy` is already normalized; averaging it and `stochValue` against `μ.weights` gives
the occupancy and value for the initial distribution. The probability-gradient form does
not require positive action probabilities.

Sources: R. S. Sutton, D. McAllester, S. Singh and Y. Mansour,
*Policy Gradient Methods for Reinforcement Learning with Function Approximation*,
NIPS 1999, Theorem 1, https://web.eecs.umich.edu/~baveja/Papers/PolicyGradientNIPS99.pdf;
A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
Section 9.1, https://rltheorybook.github.io/rltheorybook_ABJKS.pdf. -/
theorem_wanted policyGradient {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : Convexity.StdSimplex ℝ S) (U : Set E) (hU : IsOpen U)
    (π : E → StochasticPolicy S A)
    (hπ : ∀ s a, DifferentiableOn ℝ (fun t => (π t).prob s a) U)
    (θ : E) (hθ : θ ∈ U) :
    HasGradientAt (fun t => ∑ s₀, μ.weights s₀ * stochValue M γ hM hγ0 hγ1 (π t) s₀)
      ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ.weights s₀ * occupancy hM hγ0 hγ1 (π θ) s₀ s) •
        ∑ a, stochQValue hM hγ0 hγ1 (π θ) s a •
          gradient (fun t => (π t).prob s a) θ) θ ∧
    ((∀ t ∈ U, ∀ s a, 0 < (π t).prob s a) →
      HasGradientAt (fun t => ∑ s₀, μ.weights s₀ * stochValue M γ hM hγ0 hγ1 (π t) s₀)
        ((1 - γ)⁻¹ • ∑ s, (∑ s₀, μ.weights s₀ * occupancy hM hγ0 hγ1 (π θ) s₀ s) •
          ∑ a, ((π θ).prob s a * stochQValue hM hγ0 hγ1 (π θ) s a) •
            gradient (fun t => Real.log ((π t).prob s a)) θ) θ)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

end
