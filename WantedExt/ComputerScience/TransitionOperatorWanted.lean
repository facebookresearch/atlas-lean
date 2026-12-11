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
public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinMixture
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open MeasureTheory
open scoped NNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution

/-- **Transition operator on value distributions.** For finite nonempty state and action
spaces `X` and `A`, a reward–transition kernel `κ` and a stochastic policy `π`, the transition
operator `P^π` sends a return-distribution function `Z` to the family of probability measures

$$P^\pi Z(x,a) = \sum_{x',a'} P(x' \mid x,a)\,\pi(a' \mid x')\,Z(x',a').$$

The operator is specified by nonnegative weights `w x a (x', a')` summing to one and equal
to `κ.transitionProb x a x' * π.prob x' a'`, and by the probability-measure `mixture` formula.
Its sampling interpretation is the image under the return coordinate of the joint law
`∑ (x',a'), w x a (x',a') • (δ_(x',a') ⊗ Z(x',a'))`: draw the successor state according to
`P(· | x,a)`, the successor action according to `π(· | x')`, then a return from `Z(x',a')`.
Measurable singletons on the finite state space make every subset measurable, as on the page;
the action space also carries all its subsets as measurable sets to express this joint law.
The defining conditions are carried by the subtype of operators.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on
Reinforcement Learning*, ICML 2017, PMLR 70, pp. 449–458, §3.3, equation (4), p. 451.
<https://proceedings.mlr.press/v70/bellemare17a.html> -/
public def_wanted transitionOperator
    {X A : Type*} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (κ : Cslib.Algorithms.Lean.MarkovDecision.RewardTransitionKernel X A)
    (π : Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy X A) :
    {T : Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution X A →
        Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution X A //
      ∃ (w : X → A → X × A → ℝ≥0) (hw : ∀ x a, ∑ p, w x a p = 1),
        (∀ x a p, (w x a p : ℝ) = κ.transitionProb x a p.1 * π.prob p.1 p.2) ∧
        ∀ (Z : Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution X A) (x : X) (a : A),
          T Z x a = MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.mixture
            (w x a) (hw x a) (fun p ↦ Z p.1 p.2) ∧
          T Z x a = (MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.mixture
            (w x a) (hw x a) (fun p ↦ (diracProba p).prod (Z p.1 p.2))).map Prod.snd}

end Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
