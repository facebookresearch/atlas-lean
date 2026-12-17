/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineClassification
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Smoothed adversaries in online learning

In smoothed online learning, the adversary of online binary classification may not choose the
instances freely: in every round it chooses the distribution from which the instance is drawn, and
a fixed base measure `μ` bounds that distribution, which may put at most `1/σ` times the mass of
`μ` on any measurable set. This file defines

* `IsSmooth μ σ D`: the measure `D` is `σ`-smooth with respect to `μ`;
* `historyLaw κ n`: the law of the first `n` examples when an adaptive adversary draws each
  example from a kernel `κ t` applied to the examples so far;
* `IsSmoothAdversary μ σ κ`: every distribution of an instance that such an adversary plays is
  `σ`-smooth with respect to `μ`;
* `expectedRegret A H κ T`: the expected regret, as `OnlineClassification.regret` measures it, of
  an online learner `A` against a class `H` on the first `T` examples of such an adversary.

## References

* [N. Haghtalab, T. Roughgarden and A. Shetty, *Smoothed Analysis of Online and Differentially
  Private Learning*][haghtalab2020smoothed]
-/

@[expose] public section

namespace Cslib.MachineLearning.SmoothedAdversary

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **σ-smooth distribution.**
Let $\mu$ and $D$ be measures on a measurable space $X$ and let $\sigma \in [0, \infty]$. The
measure $D$ is $\sigma$-smooth with respect to $\mu$ when $D(E) \le \mu(E)/\sigma$ for every
measurable set $E \subseteq X$, the quotient being taken in $[0, \infty]$; equivalently,
$D \le \sigma^{-1}\mu$ as measures. A smaller $\sigma$ gives a weaker condition: for $\sigma = 1$
it says $D \le \mu$, and for $\sigma = 0$ only that $D$ vanishes on the measurable sets on which
$\mu$ vanishes.

Source: introduced here, for any measures $\mu$ and $D$ and any $\sigma \in [0, \infty]$, as the
$\sigma$-smoothness of [N. Haghtalab, T. Roughgarden and A. Shetty, *Smoothed Analysis of Online
and Differentially Private Learning* (§2, p. 3)][haghtalab2020smoothed], which is defined there
for a distribution with a density, as the bound $\sigma^{-1}u$ on that density, where $u$ is the
density of the uniform distribution. -/
def IsSmooth (μ : Measure X) (σ : ℝ≥0∞) (D : Measure X) : Prop :=
  ∀ E, MeasurableSet E → D E ≤ μ E / σ

/-- **Law of the examples of an adaptive adversary.**
In online binary classification, an adaptive adversary draws the example $(x_{t+1}, y_{t+1})$ of
each round, an instance $x_{t+1} \in X$ with its label $y_{t+1} \in \{0, 1\}$, from a
distribution $\kappa_t(s)$ on $X \times \{0, 1\}$ that depends on the examples
$s = ((x_1, y_1), \dots, (x_t, y_t))$ of the earlier rounds. For a sequence of kernels
$\kappa_t$ from $(X \times \{0, 1\})^t$ to $X \times \{0, 1\}$, the law of the first $n$ examples
is the measure on $(X \times \{0, 1\})^n$ that draws them in turn: for $n = 0$ it is the point
mass at the empty sequence, and the first $n + 1$ examples are the first $n$ followed by an
example drawn from $\kappa_n$ at them. In Lean, labels are Booleans, false standing for $0$ and
true for $1$; rounds are counted from $0$, so the coordinate $t$ of a sequence holds the example
of round $t + 1$ and `κ t` is the kernel of round $t + 1$. -/
noncomputable def historyLaw (κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool)) :
    (n : ℕ) → Measure (Fin n → X × Bool)
  | 0 => Measure.dirac default
  | n + 1 => (historyLaw κ n ⊗ₘ κ n).map fun p ↦ Fin.snoc p.1 p.2

/-- **Smoothed adaptive adversary.**
Let $\mu$ be a measure on a measurable space $X$ and let $\sigma \in [0, \infty]$. In online
binary classification, an adaptive adversary draws the example $(x_{t+1}, y_{t+1})$ of each
round from a distribution $\kappa_t(s)$ on $X \times \{0, 1\}$ that depends on the examples $s$
of the earlier rounds. It is $\sigma$-smooth with respect to $\mu$ when, after any earlier
examples $s$, the law of the instance $x_{t+1}$, the marginal of $\kappa_t(s)$ on $X$, is
$\sigma$-smooth with respect to $\mu$ (`IsSmooth`). The labels are not constrained: they may
depend on the earlier examples and on the instance.

Source: introduced here, for any measure $\mu$ and any $\sigma \in [0, \infty]$, as the adaptive
$\sigma$-smooth adversary of [N. Haghtalab, T. Roughgarden and A. Shetty, *Smoothed Analysis of
Online and Differentially Private Learning* (§2, p. 3)][haghtalab2020smoothed], which is defined
there for the uniform distribution and also lets the distributions depend on the hypotheses that
the learner played. -/
def IsSmoothAdversary (μ : Measure X) (σ : ℝ≥0∞)
    (κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool)) : Prop :=
  ∀ t (s : Fin t → X × Bool), IsSmooth μ σ (κ t s).fst

/-- **Expected regret of a learner facing an adaptive adversary.**
In online binary classification over $T$ rounds, let an adaptive adversary draw the example
$(x_{t+1}, y_{t+1})$ of each round from a distribution $\kappa_t(s)$ that depends on the
examples $s$ of the earlier rounds, and let a randomized online learner $A$ output in each round
the probability $p_t \in [0, 1]$ with which it predicts $1$, computed from the earlier examples
and the current instance. The expected regret of $A$ against a class $H$ of hypotheses
$h : X \to \{0, 1\}$ is the expectation, over the sequence $S$ of the $T$ examples drawn by the
adversary (`historyLaw`), of the regret of $A$ against $H$ on $S$ (`regret`):
$$\mathbb{E}_S \Bigl[\, \sum_{t=1}^T \lvert p_t - y_t \rvert - \min_{h \in H} \sum_{t=1}^T
\mathbf{1}[h(x_t) \ne y_t] \Bigr].$$
The expectation is a Bochner integral, so it is $0$ when the regret is not integrable. The
adversary sees the earlier examples, and so the probabilities $p_t$ computed from them, but not
the outcomes of the learner's random predictions, whose expected number of mistakes the regret
counts. -/
noncomputable def expectedRegret (A : List (X × Bool) → X → unitInterval) (H : Set (X → Bool))
    (κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool)) (T : ℕ) : ℝ :=
  ∫ s, OnlineClassification.regret A H (List.ofFn s) ∂historyLaw κ T

end Cslib.MachineLearning.SmoothedAdversary
