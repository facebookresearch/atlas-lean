/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution
public import CSLibExt.Algorithms.Lean.MDP.RewardTransitionKernel
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.Probability.Statistics.MallowsMetric

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open MathlibExt.Probability.Statistics.MallowsMetric
open scoped BigOperators ENNReal NNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Distributional Bellman operator.** Let $\mathcal{X}$ be a finite nonempty set of states
carrying the discrete $\sigma$-algebra and $\mathcal{A}$ a finite nonempty set of actions,
$\mathsf{p}$ a reward–transition kernel, $\pi$ a stochastic policy, and $\gamma \in [0, 1)$.
For $r \in \mathbb{R}$ write $f_{r,\gamma}(t) = r + \gamma t$, and for a Borel probability
measure $\nu$ on $\mathbb{R}$ write $(f_{r,\gamma})_\# \nu$ for its pushforward. The operator
$\mathcal{T}^\pi : \mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}} \to
\mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$ is defined on all return-distribution
functions by, for Borel $B \subseteq \mathbb{R}$,
$$(\mathcal{T}^\pi \eta)^{(x,a)}(B) = \sum_{(x',a')} \pi(a' \mid x')
  \int_{\mathbb{R}} (f_{r,\gamma})_\# \eta^{(x',a')}(B) \, \mathsf{p}(dr, x' \mid x,a),$$
with $\mathsf{p}(\cdot, x' \mid x,a)$ the reward measures. The convolution form of the same
measure is `distributionalBellmanOperator_eq_conv`.
For finite $\mathcal{X}$, measurable singletons make every subset measurable, realizing the
discrete $\sigma$-algebra.

Sources: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on
Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.3, eqs. (4)–(5);
M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.3,
Definition 1 and eq. (3); J. Gerstenberg, R. Neininger and D. Spiegel, *On solutions of the
distributional Bellman equation*, Electronic Research Archive 31(8) (2023), Section 1.2,
eq. (1.5) and Remark 3. -/
def_wanted distributionalBellmanOperator {X A : Type*} [MeasurableSpace X]
    [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    [Fintype A] [Nonempty A]
    (κ : RewardTransitionKernel X A)
    (π : Simplex.StochasticPolicy X A) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    { T : ReturnDistribution X A → ReturnDistribution X A //
      (∀ (η : ReturnDistribution X A) (x : X) (a : A) (B : Set ℝ),
        MeasurableSet B →
          ((T η x a : Measure ℝ) B =
            ∑ x' : X, ∑ a' : A, ENNReal.ofReal (π.prob x' a') *
              ∫⁻ r, (((η x' a').map (fun t : ℝ => r + γ * t)) : Measure ℝ) B
                ∂(κ.rewardMeasure x a x')))
      }

/-- **Convolution form of the distributional Bellman operator.** Let $\mathcal{X}$ be a finite
nonempty set of states carrying the discrete $\sigma$-algebra and $\mathcal{A}$ a finite nonempty
set of actions, $\mathsf{p}$ a reward–transition kernel, $\pi$ a stochastic policy, and
$\gamma \in [0, 1)$. Let `T` be an operator on return-distribution functions satisfying the
defining formula of `distributionalBellmanOperator`: for every return-distribution function
$\eta$, every pair $(x, a)$ and every Borel $B \subseteq \mathbb{R}$,
$$(T \eta)^{(x,a)}(B) = \sum_{(x',a')} \pi(a' \mid x')
  \int_{\mathbb{R}} (f_{r,\gamma})_\# \eta^{(x',a')}(B) \, \mathsf{p}(dr, x' \mid x,a),$$
with $f_{r,\gamma}(t) = r + \gamma t$ and $\mathsf{p}(\cdot, x' \mid x,a)$ the reward measures.
Then, writing $S_\gamma(t) = \gamma t$ and $*$ for convolution, with $P(x' \mid x,a)$ the
next-state masses and $\rho_{x,a,x'}$ the conditional reward laws, $(T \eta)^{(x,a)}$ is the
mixture over the successor pairs of positive transition mass,
$$(T \eta)^{(x,a)} = \sum_{(x',a') : P(x' \mid x,a) > 0} P(x' \mid x,a) \,
  \pi(a' \mid x') \; \rho_{x,a,x'} * (S_\gamma)_\# \eta^{(x',a')}.$$
This is a derived consequence of the defining formula. -/
theorem_wanted distributionalBellmanOperator_eq_conv {X A : Type*} [MeasurableSpace X]
    [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    [Fintype A] [Nonempty A]
    (κ : RewardTransitionKernel X A)
    (π : Simplex.StochasticPolicy X A) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (T : ReturnDistribution X A → ReturnDistribution X A)
    (hT : ∀ (η : ReturnDistribution X A) (x : X) (a : A) (B : Set ℝ),
        MeasurableSet B →
          ((T η x a : Measure ℝ) B =
            ∑ x' : X, ∑ a' : A, ENNReal.ofReal (π.prob x' a') *
              ∫⁻ r, (((η x' a').map (fun t : ℝ => r + γ * t)) : Measure ℝ) B
                ∂(κ.rewardMeasure x a x')))
    (η : ReturnDistribution X A) (x : X) (a : A) :
    (T η x a : Measure ℝ) =
      ∑ x' : {x' : X // 0 < κ.transitionProb x a x'}, ∑ a' : A,
        ENNReal.ofReal (κ.transitionProb x a x'.val * π.prob x'.val a') •
          ((conv ⟨κ.condRewardLaw x a x'.val,
            κ.isProbabilityMeasure_condRewardLaw (ne_of_gt x'.property)⟩
            ((η x'.val a').map (fun t : ℝ => γ * t))) : Measure ℝ)

end Cslib.Algorithms.Lean.MarkovDecision
