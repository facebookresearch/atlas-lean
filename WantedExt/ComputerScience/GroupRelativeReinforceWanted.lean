/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GroupRelativeReinforce
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Cslib.MachineLearning.GroupRelativeReinforce

/-- **Group-relative REINFORCE as a consistency-loss gradient step.** For any group of
at least two responses to one prompt, with `τ > 0` and strictly positive sampled policy
values at the current parameter, the negative gradient of the pairwise consistency loss
(`consistencyLoss`) equals `2 * τ / (1 + τ) ^ 2` times the group-relative REINFORCE
direction (`direction`), and this multiplier is strictly positive. The loss sums only
unordered pairs `i < j`, with normalization `1 / K ^ 2` and denominator `(1 + τ) ^ 2`.
The baseline includes each response's own reward. Responses may repeat; no sampling law
is assumed.

The parameter space is Euclidean. The policy function represents an extension from the
open parameter domain `U`; each sampled log-likelihood is differentiable at `θt` within
`U`. Rewards and reference log-probabilities remain fixed during differentiation.

Source: C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding,
*Group-Relative REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths
About GRPO and Its Friends*, ICLR 2026, Section 1, equation (1a), and Section 2.2,
equations (3)–(7). -/
public theorem_wanted neg_gradient_pairwiseConsistencyLoss_eq
    {Prompt Response : Type*} {d K : ℕ}
    (r : Prompt → Response → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → Prompt → Response → ℝ)
    (x : Prompt) (ys : Fin K → Response) (hK : 2 ≤ K)
    (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (θt : EuclideanSpace ℝ (Fin d)) (hθt : θt ∈ U)
    (hπ : ∀ i : Fin K, 0 < π θt x (ys i))
    (hlog : ∀ i : Fin K,
      DifferentiableWithinAt ℝ (fun θ => Real.log (π θ x (ys i))) U θt)
    (τ : ℝ) (hτ : 0 < τ) :
    -gradient (consistencyLoss π r x ys τ θt) θt =
        (2 * τ / (1 + τ) ^ 2) • direction π r x ys θt ∧
      0 < 2 * τ / (1 + τ) ^ 2

end Cslib.MachineLearning.GroupRelativeReinforce
