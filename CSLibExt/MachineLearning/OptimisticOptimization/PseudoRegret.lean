/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.NoisyEvaluations

/-!
# The cumulative pseudo-regret

For noisy evaluations `ν` on a nonempty measurable space `X`, with mean-payoff function `f` and
best mean payoff `f*`, the cumulative pseudo-regret after `n` rounds is the function
`R_n = n f* - ∑_{t=1}^{n} f(X_t)` of the history `(X_1, Y_1, …, X_n, Y_n)`: the rewards `Y_t` of
the cumulative regret `n f* - ∑_{t=1}^{n} Y_t` are replaced by the mean payoffs `f(X_t)` of the
evaluated points. It is a random variable on the histories, the sample space of the interaction
`interaction ν π n` of every strategy `π` with `ν`.

## Main definitions

* `pseudoRegret ν n`: the cumulative pseudo-regret after `n` rounds, a function on the histories
  of length `n`.

## Main statements

* `measurable_pseudoRegret`: the cumulative pseudo-regret is measurable.
* `pseudoRegret_nonneg`: the cumulative pseudo-regret is nonnegative, as `f ≤ f*`.

## Conventions

Rounds are counted from `0`, as for `History`: for a history `h : History X n` and `t : Fin n`,
`(h t).1` is the point `X_{t+1}`, so the sum over `t : Fin n` is the sum over the rounds
`1, …, n`. The number `n` is cast to `ℝ`, and `n = 0` gives `R_0 = 0`. The best mean payoff
`bestMeanPayoff ν` is the supremum in `ℝ` of the mean-payoff function, whose values are in
`[0, 1]`.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning
  Research 12 (2011), 1655–1695, Section 2.
-/

@[expose] public section

open MeasureTheory Finset

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} [MeasurableSpace X] [Nonempty X]

/-- **Cumulative pseudo-regret.** Consider the interaction over `n` rounds of a strategy and a
Markov kernel `ν` from a nonempty measurable space `𝒳` to `[0, 1]`, with mean-payoff function `f`
and best mean payoff `f* = sup_𝒳 f`. The cumulative pseudo-regret after `n` rounds is the random
variable `R_n = n f* - ∑_{t=1}^{n} f(X_t)`.

Source: S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
Learning Research 12 (2011), 1655–1695, Section 2 (pp. 1659–1660): "Finally, we define the
cumulative pseudo-regret as R_n = n f* − ∑_{t=1}^n f(X_t), that is, the actual rewards used in the
definition of the regret are replaced by the mean-payoffs of the arms pulled."

In Lean, the space `𝒳` is the type `X`, `ν` is `NoisyEvaluations X`, and `pseudoRegret ν n` is a
function on the histories of length `n`, the sample space of `interaction ν π n` for every
strategy `π`; the strategy enters only through the law of the history. It is measurable
(`measurable_pseudoRegret`). Rounds are counted from `0`: for `t : Fin n`, `(h t).1` is the point
`X_{t+1}`. The best mean payoff is `bestMeanPayoff ν`, the supremum in `ℝ` of the mean-payoff
function `meanPayoff ν`, whose values are in `[0, 1]` (`meanPayoff_mem_Icc`). -/
noncomputable def pseudoRegret (ν : NoisyEvaluations X) (n : ℕ) (h : History X n) : ℝ :=
  n * bestMeanPayoff ν - ∑ t : Fin n, meanPayoff ν (h t).1

variable (ν : NoisyEvaluations X)

theorem measurable_pseudoRegret (n : ℕ) : Measurable (pseudoRegret ν n) :=
  measurable_const.sub <| Finset.measurable_sum _ fun t _ ↦
    (measurable_meanPayoff ν).comp (measurable_pi_apply t).fst

/- The cumulative pseudo-regret is the sum of the gaps `f* - f(X_t)` of the rounds. -/
theorem pseudoRegret_eq_sum {n : ℕ} (h : History X n) :
    pseudoRegret ν n h = ∑ t : Fin n, (bestMeanPayoff ν - meanPayoff ν (h t).1) := by
  rw [pseudoRegret, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem pseudoRegret_nonneg {n : ℕ} (h : History X n) : 0 ≤ pseudoRegret ν n h := by
  rw [pseudoRegret, sub_nonneg]
  calc ∑ t : Fin n, meanPayoff ν (h t).1 ≤ ∑ _t : Fin n, bestMeanPayoff ν :=
        Finset.sum_le_sum fun t _ ↦ meanPayoff_le_bestMeanPayoff ν _
    _ = n * bestMeanPayoff ν := by simp

end Cslib.MachineLearning.OptimisticOptimization
