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
Its sampling interpretation, the image under the return coordinate of the joint law
`∑ (x',a'), w x a (x',a') • (δ_(x',a') ⊗ Z(x',a'))` (draw the successor state according to
`P(· | x,a)`, the successor action according to `π(· | x')`, then a return from `Z(x',a')`), is
`transitionOperator_eq_map_snd`.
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
            (w x a) (hw x a) (fun p ↦ Z p.1 p.2)}

/-- **The transition operator is the law of a sampled successor's return.** For finite nonempty
state and action spaces `X` and `A`, a reward–transition kernel `κ` and a stochastic policy `π`,
let `T` be an operator on return-distribution functions given, as in `transitionOperator`, by
nonnegative weights `w x a (x', a') = P(x' | x, a) π(a' | x')` summing to one and the mixture
formula `T Z (x, a) = ∑ (x', a'), w x a (x', a') Z(x', a')`. Then every `T Z (x, a)` is also the
image under the return coordinate of the joint law
`∑ (x', a'), w x a (x', a') • (δ_(x', a') ⊗ Z(x', a'))`: the law of a return drawn from
`Z(X', A')` with `X' ∼ P(· | x, a)` and `A' ∼ π(· | X')`.

The operator is that of Bellemare, Dabney and Munos (§3.3, equation (4)); this sampling form is
an elementary consequence of its mixture formula, since taking the image commutes with finite
convex combinations and the image of `δ_(x', a') ⊗ Z(x', a')` under the return coordinate is
`Z(x', a')`. -/
public theorem_wanted transitionOperator_eq_map_snd
    {X A : Type*} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (κ : Cslib.Algorithms.Lean.MarkovDecision.RewardTransitionKernel X A)
    (π : Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy X A)
    (T : Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution X A →
        Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution X A)
    (w : X → A → X × A → ℝ≥0) (hw : ∀ x a, ∑ p, w x a p = 1)
    (hwκπ : ∀ x a p, (w x a p : ℝ) = κ.transitionProb x a p.1 * π.prob p.1 p.2)
    (hT : ∀ (Z : Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution X A) (x : X) (a : A),
      T Z x a = MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.mixture
        (w x a) (hw x a) (fun p ↦ Z p.1 p.2))
    (Z : Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution X A) (x : X) (a : A) :
    T Z x a = (MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.mixture
      (w x a) (hw x a) (fun p ↦ (diracProba p).prod (Z p.1 p.2))).map Prod.snd

end Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
