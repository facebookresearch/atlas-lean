/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.AdaBoost

namespace Cslib.MachineLearning.AdaBoost

open Cslib.MachineLearning.Perceptron (sign)

/-- **Exponential decay of AdaBoost's empirical margin distribution.** On a nonempty sample
with Boolean labels interpreted as `±1`, a deterministic learner with edge `γ ∈ (0, 1/2)`
in every executed round has margin error at most `B ρ ^ (T / 2)` for `ρ ∈ [0, 2γ]`, where
`B ρ = (1 - 2γ) ^ (1 - ρ) * (1 + 2γ) ^ (1 + ρ)`. This base is strictly below one when
`ρ ∈ [0, γ)`, giving exponential decay in the number of rounds.

The learner records predictions on the sample, so feature values need no separate binder.
The first zero-error hypothesis before `T` supplies the normalized score and gives every point
margin one. When `T = 0`, the score is zero by the convention `0 / 0 = 0`, and the margin bound
is `1 ≤ 1`. The edge hypothesis `heps` applies to every reached round, including the first
perfect round, and imposes no condition on rounds after stopping. The stronger global
`WeakLearner` assumption is therefore unnecessary. The nonperfect case refines the product
estimate `marginErr_le`.

The source does not prove the clauses about a round with zero weighted error or about `T = 0`:
they follow from the conventions of `stoppedScore`.

Sources: Schapire, Freund, Bartlett and Lee, *Boosting the Margin: A New Explanation for the
Effectiveness of Voting Methods*, Annals of Statistics 26(5) (1998), 1651–1686, Theorem 5 and the
bound that follows it for `ε_t ≤ 1/2 - γ`; Mohri, Rostamizadeh and Talwalkar, *Foundations of
Machine Learning*, second edition (2018), Theorem 7.7 and (7.18). -/
public theorem_wanted margin_decay {m : ℕ} (hm : 0 < m) (y : Fin m → Bool)
    (wl : (Fin m → ℝ) → Fin m → Bool) (γ : ℝ) (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2)
    (T : ℕ)
    (heps : ∀ t < T, (∀ s < t, eps y wl s ≠ 0) → eps y wl t ≤ 1 / 2 - γ) :
    let B : ℝ → ℝ := fun ρ => (1 - 2 * γ) ^ (1 - ρ) * (1 + 2 * γ) ^ (1 + ρ)
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 2 * γ →
      stoppedMarginErr y wl ρ T ≤ B ρ ^ ((T : ℝ) / 2)) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < γ → B ρ < 1) ∧
    ((∃ t < T, eps y wl t = 0) → ∀ i : Fin m, sign (y i) * stoppedScore y wl T i = 1)

end Cslib.MachineLearning.AdaBoost
