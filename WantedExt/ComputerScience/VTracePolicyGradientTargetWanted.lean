/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.VTrace
public import CSLibExt.Algorithms.Lean.MDP.ImportanceSamplingEstimators
public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference

/-! # Unbiasedness of the V-trace policy-gradient target -/

public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.VTrace

open Simplex (StochasticPolicy stochValue stochQValue)

universe u

/-- The V-trace truncation level `ρ̄` is nonnegative. -/
theorem Parameters.rhoBar_nonneg (P : Parameters) : 0 ≤ P.rhoBar :=
  P.cBar_nonneg.trans P.cBar_le_rhoBar

open Classical in
/-- **The V-trace policy-gradient target is unbiased.** In a finite stochastic MDP, with
`0 ≤ γ < 1`, `ρ̄ ≥ c̄ ≥ 0` and positive clipped normalization at every state, let `πρ` be the
policy evaluated by V-trace and use its exact value `V = V^{πρ}`. For every time `s`, horizon
`n ≥ 1`, state `x` and action `a`, the expectation of `q_s = r(x, a) + γ v_{s+1}` for a
trajectory initialized at `(x_s, a_s) = (x, a)` and continued under `μ` is `Q^{πρ}(x, a)`.

The conditional expectation is written as a finite sum: first draw the successor state `y`
from `M.prob x a`, then draw the `n`-transition history from `HistoryPolicy.law` under `μ`
starting at `y`. The family `τ` reads each positive-mass history as the existing V-trace
segment starting at `s + 1`, with its states, actions and MDP rewards. Zero-mass histories
contribute zero, so no full-support assumption on `μ` is required, including at `(x, a)`.
Finiteness is the tabular setting of the source's supplementary analysis.

Source: L. Espeholt et al., *IMPALA: Scalable Distributed Deep-RL with Importance Weighted
Actor-Learner Architectures*, ICML 2018, PMLR 80, pp. 1407–1416, Section 4.2 and supplementary
material; https://arxiv.org/abs/1802.01561v3. -/
theorem_wanted policyGradientTarget_unbiased
    {X A : Type u} [Fintype X] [Fintype A] [DecidableEq X]
    (M : MDP X A ℝ) (hM : M.Stochastic) (P : Parameters)
    (π μ : StochasticPolicy X A)
    (hZ : ∀ y, 0 < ∑ b, min (P.rhoBar * μ.prob y b) (π.prob y b))
    (s n : ℕ) (hn : 1 ≤ n)
    (τ : (y : X) → (h : History X A n) →
      0 < (HistoryPolicy.law M hM μ.toHistoryPolicy y n h).toReal → Segment μ)
    (hτ : ∀ y h hh, (τ y h hh).start = s + 1 ∧ (τ y h hh).length = n)
    (hstate : ∀ y h hh (i : Fin (n + 1)),
      (τ y h hh).state (s + 1 + i.val) = ((History.pathEquiv X A n).symm h).1 i)
    (haction : ∀ y h hh (i : Fin n),
      (τ y h hh).action (s + 1 + i.val) = ((History.pathEquiv X A n).symm h).2 i)
    (hreward : ∀ y h hh (i : Fin n),
      (τ y h hh).reward (s + 1 + i.val) =
        M.reward ((τ y h hh).state (s + 1 + i.val))
          ((τ y h hh).action (s + 1 + i.val))) :
    let πρ := evaluatedStochasticPolicy P.rhoBar P.rhoBar_nonneg π μ hZ
    let V := stochValue M P.discount hM P.discount_nonneg P.discount_lt_one πρ
    ∀ (x : X) (a : A),
      M.reward x a + P.discount *
        (∑ y, M.prob x a y *
          ∑ h : History X A n,
            if hh : 0 < (HistoryPolicy.law M hM μ.toHistoryPolicy y n h).toReal then
              (HistoryPolicy.law M hM μ.toHistoryPolicy y n h).toReal *
                nStepTarget P π μ V (τ y h hh)
            else 0) =
        stochQValue hM P.discount_nonneg P.discount_lt_one πρ x a

end Cslib.Algorithms.Lean.MarkovDecision.VTrace
