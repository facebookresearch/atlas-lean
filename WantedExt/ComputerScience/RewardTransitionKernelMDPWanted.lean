/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Finite MDP with a joint reward and next-state kernel: wanted statement

In distributional reinforcement learning, a finite Markov decision process draws the
immediate reward and the next state jointly: every state–action pair carries a probability
law on `ℝ × X`, so the reward is random and may depend on the next state. The next-state
masses `P(x' | x, a)` of such a joint kernel are the transition probabilities of a
stochastic Markov decision process on the finite state and action spaces with real
entries (`MDP.Stochastic`); each reward slice `p(·, x' | x, a)` is a finite measure on `ℝ`
of mass `P(x' | x, a)` whose normalization, when `P(x' | x, a) > 0`, is the conditional
reward law; and the reward moments `M_q` satisfy `M_1 ≤ M_q` whenever `M_q < ∞`. The
proofs, by finite additivity of the real masses over the measurable singletons of the
finite state space and by Jensen's inequality, are deferred here.

Sources: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of
Categorical Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1,
Section 2.1 (joint kernel on finite state and action spaces) and Section 2.2
(`γ ∈ [0, 1)`); M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on
Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 2 (the MDP
`(X, A, R, P, γ)` with random reward) and Section 3.3 (product kernels).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open MeasureTheory Set
open scoped ENNReal

/-- **Next-state masses of a joint reward–transition kernel.** Let `X` be a set of states
carrying a `σ`-algebra and `A` a set of actions, and give `ℝ` its Borel sets. For a joint
kernel `p` assigning to each state–action pair `(x, a)` a measure on `ℝ × X`, the mass
`P(x' | x, a)` at a next state `x'` is the real mass of the set `ℝ × {x'}`:
`P(x' | x, a) = p(ℝ × {x'} | x, a)`. When `{x'}` is measurable, this is the probability
that the next state is `x'`, the transition probability from `(x, a)` to `x'`. -/
noncomputable def jointTransitionProb {X A : Type*} [MeasurableSpace X]
    (p : X → A → Measure (ℝ × X)) (x : X) (a : A) (x' : X) : ℝ :=
  (p x a).real (Set.univ ×ˢ {x'})

/-- **Reward-slice measure of a joint kernel.** Let `X` be a set of states carrying a
`σ`-algebra and `A` a set of actions, and give `ℝ` its Borel sets. For a joint kernel `p`
assigning to each `(x, a)` a measure on `ℝ × X`, the reward slice `p(·, x' | x, a)` at a
next state `x'` is the measure on `ℝ` with `p(B, x' | x, a) = p(B × {x'} | x, a)` for
Borel sets `B`: a finite measure of total mass `P(x' | x, a)`. -/
noncomputable def jointRewardSlice {X A : Type*} [MeasurableSpace X]
    (p : X → A → Measure (ℝ × X)) (x : X) (a : A) (x' : X) : Measure ℝ :=
  Measure.map Prod.fst ((p x a).restrict (Set.univ ×ˢ {x'}))

/-- **Conditional reward law given the next state.** For a joint kernel `p` as above, the
conditional reward law `ρ_{x,a,x'}` is the reward slice `p(·, x' | x, a)` normalized by its
mass `P(x' | x, a)`. It is used only when `P(x' | x, a) > 0`, where it is a probability
measure; the page leaves it undefined at `P(x' | x, a) = 0` and no statement uses it
there. -/
noncomputable def jointCondRewardLaw {X A : Type*} [MeasurableSpace X]
    (p : X → A → Measure (ℝ × X)) (x : X) (a : A) (x' : X) : Measure ℝ :=
  (ENNReal.ofReal (jointTransitionProb p x a x'))⁻¹ • jointRewardSlice p x a x'

/-- **Reward moment.** For `1 ≤ q`, the `q`-th reward moment of a joint kernel `p` on
finite state and action spaces is `M_q = max_{(x,a)} (∫ |r|^q dp(· | x, a))^{1/q} ∈ [0, ∞]`,
an extended nonnegative real. No moment condition is standing: results that need
`M_q < ∞` assume it explicitly. -/
noncomputable def jointRewardMoment {X A : Type*} [Fintype X] [Fintype A]
    [MeasurableSpace X] (p : X → A → Measure (ℝ × X)) (q : ℝ) : ENNReal :=
  (Finset.univ : Finset (X × A)).sup
    fun xa => ((∫⁻ rx, ENNReal.ofReal (|rx.1| ^ q) ∂(p xa.1 xa.2)) ^ (q⁻¹ : ℝ))

/-- **Mean reward.** For a joint kernel `p` as above, the mean reward at `(x, a)` is
`r̄(x, a) = ∫ r p(dr, dx' | x, a)`. It is used only under the explicit hypothesis
`M_1 < ∞`, which makes the reward integrable; without it the integral may be undefined. -/
noncomputable def jointMeanReward {X A : Type*} [MeasurableSpace X]
    (p : X → A → Measure (ℝ × X)) (x : X) (a : A) : ℝ :=
  ∫ rx, rx.1 ∂(p x a)

/-- **A joint reward–transition kernel induces a stochastic MDP, with reward slices,
conditional laws and moments** (Rowland, Bellemare, Dabney, Munos and Teh, AISTATS 2018,
arXiv:1802.08163v1, Sections 2.1–2.2; Bellemare, Dabney and Munos, ICML 2017,
arXiv:1707.06887v1, Sections 2–3.3): let `X` and `A` be finite nonempty sets of states
and actions, with every subset of `X` measurable, let `γ ∈ [0, 1)` be the discount factor,
and let `p` assign to each `(x, a)` a probability measure on `ℝ × X`, with the Borel sets
on `ℝ`. Then for every reward function `r`, the Markov decision process on `X` and `A`
with real entries, rewards `r` and the next-state masses `P(x' | x, a)` as transition
probabilities is stochastic; each reward slice is a finite measure of mass `P(x' | x, a)`;
the conditional law is a probability measure whenever `P(x' | x, a) > 0`, and equals the
reward marginal for product kernels; `M_q < ∞` gives `M_1 ≤ M_q` for `1 ≤ q`; and
`M_1 < ∞` makes the reward integrable. The discount factor plays no role in these
conclusions. -/
public theorem_wanted stochasticMDP_of_jointKernel
    {X A : Type*} [Fintype X] [Fintype A] [Nonempty X] [Nonempty A]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (p : X → A → Measure (ℝ × X)) (hp : ∀ x a, IsProbabilityMeasure (p x a))
    (r : X → A → ℝ) :
    ({ reward := r, prob := fun x a x' => jointTransitionProb p x a x' } : MDP X A ℝ).Stochastic
    ∧ (∀ x a x', IsFiniteMeasure (jointRewardSlice p x a x'))
    ∧ (∀ x a x', (jointRewardSlice p x a x').real Set.univ
        = jointTransitionProb p x a x')
    ∧ (∀ x a x', 0 < jointTransitionProb p x a x' →
        IsProbabilityMeasure (jointCondRewardLaw p x a x'))
    ∧ (∀ (R : X → A → Measure ℝ) (ν : X → A → Measure X),
        (∀ x a, IsProbabilityMeasure (R x a)) →
        (∀ x a, p x a = (R x a).prod (ν x a)) →
        ∀ x a x', 0 < jointTransitionProb p x a x' →
          jointCondRewardLaw p x a x' = R x a)
    ∧ (∀ q : ℝ, 1 ≤ q → jointRewardMoment p q < ∞ →
        jointRewardMoment p 1 ≤ jointRewardMoment p q)
    ∧ (jointRewardMoment p 1 < ∞ →
        ∀ x a, Integrable (fun rx : ℝ × X => rx.1) (p x a))

end Cslib.Algorithms.Lean.MarkovDecision
