/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Finite MDPs with a joint reward and next-state kernel

In distributional reinforcement learning, a finite Markov decision process draws the immediate
reward and the next state jointly. With states `X` and actions `A`, a reward–transition kernel
`κ : RewardTransitionKernel X A` assigns to each state–action pair `(x, a)` a probability measure
`κ.law x a` on `ℝ × X`, written `p(· | x, a)`, with the Borel sets on `ℝ` and the product
σ-algebra on `ℝ × X`. The model takes `X` and `A` finite and nonempty and measures every subset of
`X`; here the definitions need none of this, and each result states the finiteness, nonemptiness
and measurability it uses. For finite `X`, measurable singletons (`MeasurableSingletonClass X`)
make every subset of `X` measurable.

The slice of `p(· | x, a)` at a next state `x'` is defined through the set `ℝ × {x'}`, which is
an event exactly when `{x'}` is measurable; the masses below are outer measures of such sets.
They are probabilities of next states when singletons are measurable, but not in general: with
the trivial σ-algebra on two states, both sets `ℝ × {x'}` have mass `1` under every probability
measure.

## Main definitions

* `RewardTransitionKernel X A`: the kernel `p`.
* `κ.rewardMeasure x a x'`: the measure `p(·, x' | x, a)` on `ℝ`, the restriction of
  `p(· | x, a)` to the set `ℝ × {x'}` projected to the reward coordinate, given on Borel sets `B`
  by the outer measure `p(B, x' | x, a) = p(B × {x'} | x, a)` (`rewardMeasure_apply`).
* `κ.transitionProb x a x'`: the real number `P(x' | x, a) = p(ℝ, x' | x, a)`, the outer mass of
  the set `ℝ × {x'}`. When `{x'}` is measurable, it is the probability that the next state is
  `x'`, the transition probability.
* `κ.condRewardLaw x a x'`: `ρ_{x,a,x'} = p(·, x' | x, a) / P(x' | x, a)`, the projection to the
  reward coordinate of `p(· | x, a)` restricted to the set `ℝ × {x'}` and normalized by its mass
  (Mathlib's `ProbabilityTheory.cond`). When `{x'}` is measurable and `P(x' | x, a) > 0`, it is
  the law of the reward given the event that the next state is `x'`. It is the zero measure when
  `P(x' | x, a) = 0`, a case the model leaves undefined.
* `κ.rewardMoment q`: the reward moment `M_q = sup_{(x,a)} (∫ |r|^q p(dr, dx' | x, a))^{1/q}` in
  `[0, ∞]`, Mathlib's `eLpNorm'` of the reward coordinate (the model takes `1 ≤ q < ∞`).
* `κ.meanReward x a`: the mean reward `r̄(x, a) = ∫ r p(dr, dx' | x, a)`, a Bochner integral, so
  `0` when the reward is not integrable against `p(· | x, a)`.

## Main results

* `rewardMeasure_univ`: each `p(·, x' | x, a)` is a finite measure of total mass `P(x' | x, a)`.
* `transitionProb_stochastic`: for finite `X` with measurable singletons and any reward function
  `r`, the Markov decision process with rewards `r` and the masses `P(x' | x, a)` as transition
  probabilities is stochastic (`MDP.Stochastic`).
* `condRewardLaw_eq_smul`: `ρ_{x,a,x'} = P(x' | x, a)⁻¹ • p(·, x' | x, a)`, and
  `isProbabilityMeasure_condRewardLaw`: when `P(x' | x, a) ≠ 0`, `ρ_{x,a,x'}` is a probability
  measure.
* `rewardMoment_mono`: `M_p ≤ M_q` for `0 < p ≤ q`, so `M_1 ≤ M_q` for `q ≥ 1` (Jensen's
  inequality), with no finiteness hypothesis.
* `rewardMoment_one_lt_top_iff`: for finite `X` and `A`, `M_1 < ∞` if and only if the reward is
  integrable against every `p(· | x, a)`, so that `r̄(x, a)` is then the integral of an integrable
  function; `rewardMoment_one_eq_top_of_fst_eq_cauchyMeasure`: if the reward has a Cauchy law
  with a positive scale at some pair, then `M_1 = ∞`, the reward is not integrable there, and
  `r̄` takes there the Bochner integral's default value `0`.
* `law_eq_prod_iff`: for finite `X` with measurable singletons, `p(· | x, a) = ν ⊗ P(· | x, a)`
  (a product kernel at `(x, a)`, with `P(· | x, a)` the next-state marginal) if and only if
  `ρ_{x,a,x'} = ν` for every `x'` with `P(x' | x, a) ≠ 0`; `indepFun_fst_snd_iff` is the same
  for the reward marginal `ν` in the language of independent random variables, and
  `law_ne_prod_of_condRewardLaw_ne`: for `X` with measurable singletons, if two next states with
  `P(x' | x, a) ≠ 0` have different conditional reward laws, then `p(· | x, a)` is no product
  `ν ⊗ P(· | x, a)`.

## Other statements

These have no pages of their own.

* `toKernel`, `toKernel_apply`: for countable `X` and `A` with measurable singletons, the kernel
  as a Markov kernel of Mathlib (`ProbabilityTheory.Kernel` with `IsMarkovKernel`) from
  `X × A` to `ℝ × X`.
* `rewardMeasure_apply`, `rewardMeasure_univ_eq`, `transitionProb_eq`, `transitionProb_nonneg`,
  `ofReal_transitionProb_ne_zero`, `law_preimage_snd_singleton`, `law_snd_singleton`: the slice of
  `p(· | x, a)` at a next state, and its mass `P(x' | x, a)`, the mass of `{x'}` under the
  next-state marginal `P(· | x, a)` (the last for `X` with measurable singletons).
* `rewardMeasure_eq_smul_condRewardLaw`: `p(·, x' | x, a) = P(x' | x, a) • ρ_{x,a,x'}` for every
  `x'`; `condRewardLaw_real_apply`: `ρ_{x,a,x'}(B) = p(B, x' | x, a) / P(x' | x, a)` in `ℝ`;
  `condRewardLaw_eq_zero`: the zero-measure convention when `P(x' | x, a) = 0`;
  `condRewardLaw_eq_condDistrib`: for `X` with measurable singletons and `P(x' | x, a) ≠ 0`,
  `ρ_{x,a,x'}` is Mathlib's regular conditional distribution `condDistrib` of the reward given
  the next state, evaluated at `x'`.
* `eLpNorm'_le_rewardMoment` and `exists_rewardMoment_eq`: `M_q` bounds every pair's moment and,
  for finite nonempty `X` and `A`, is attained, so the supremum is a maximum;
  `rewardMoment_one_le`: `M_1 ≤ M_q` for `q ≥ 1`;
  `integrable_fst_of_rewardMoment_one_lt_top`: the "only if" half of
  `rewardMoment_one_lt_top_iff`, which needs no finiteness.
* `rewardMeasure_eq_of_law_eq_prod` and `condRewardLaw_eq_of_law_eq_prod`: for `X` with
  measurable singletons and a product kernel `p(· | x, a) = ν ⊗ P(· | x, a)`,
  `p(·, x' | x, a) = P(x' | x, a) • ν` for every `x'`, and `ρ_{x,a,x'} = ν` when
  `P(x' | x, a) ≠ 0` (the "only if" half of `law_eq_prod_iff`, which needs no finiteness).

Policies for this model are the stochastic policies `Simplex.StochasticPolicy X A`. The discount
factor `γ ∈ [0, 1)` of the model plays no role in these definitions and results.

## References

* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on
  Artificial Intelligence and Statistics (AISTATS 2018), arXiv:1802.08163v1: Section 2.1 (the
  joint kernel `p : X × A → P(ℝ × X)` on finite state and action spaces), Section 2.2
  (`γ ∈ [0, 1)`) and Section 2.3, equation (3) (the integrals against `p(dr, x' | x, a)`).
* M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
  Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017),
  arXiv:1707.06887v1: Section 2 (the MDP `(X, A, R, P, γ)` with a random reward `R` and a
  transition kernel `P(· | x, a)`; Section 2.1, the expected reward function), Section 3.2
  (value distributions with bounded moments) and Section 3.3 (the reward, the transition and the
  next-state value distribution are assumed independent).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Reward–transition kernel.** Let $\mathcal{X}$ be a set of states carrying a
$\sigma$-algebra and $\mathcal{A}$ a set of actions, and give $\mathbb{R}$ its Borel sets and
$\mathbb{R} \times \mathcal{X}$ the product $\sigma$-algebra. A reward–transition kernel assigns to
each state–action pair $(x, a) \in \mathcal{X} \times \mathcal{A}$ a probability measure
$\mathsf{p}(\cdot \mid x, a)$ on $\mathbb{R} \times \mathcal{X}$, the joint law of the immediate
reward and the next state.

Neither $\mathcal{X}$ nor $\mathcal{A}$ need be finite, and the $\sigma$-algebra of $\mathcal{X}$
is arbitrary.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, which takes
$\mathcal{X}$ and $\mathcal{A}$ finite and the kernel
$\mathsf{p} : \mathcal{X} \times \mathcal{A} \to \mathscr{P}(\mathbb{R} \times \mathcal{X})$. -/
@[ext]
structure RewardTransitionKernel (X A : Type*) [MeasurableSpace X] where
  /-- The joint law `p(· | x, a)` of the immediate reward and the next state. -/
  law : X → A → Measure (ℝ × X)
  /-- Each joint law is a probability measure. -/
  isProbabilityMeasure_law (x : X) (a : A) : IsProbabilityMeasure (law x a)

namespace RewardTransitionKernel

attribute [instance] isProbabilityMeasure_law

variable {X A : Type*} [MeasurableSpace X] (κ : RewardTransitionKernel X A)

-- For countable states and actions whose singletons are measurable, the kernel is a Markov
-- kernel in Mathlib's sense from the state–action pairs to `ℝ × X`.
noncomputable def toKernel [MeasurableSpace A] [Countable X] [Countable A]
    [MeasurableSingletonClass X] [MeasurableSingletonClass A] : Kernel (X × A) (ℝ × X) :=
  Kernel.ofFunOfCountable fun p ↦ κ.law p.1 p.2

theorem toKernel_apply [MeasurableSpace A] [Countable X] [Countable A]
    [MeasurableSingletonClass X] [MeasurableSingletonClass A] (p : X × A) :
    κ.toKernel p = κ.law p.1 p.2 :=
  rfl

instance [MeasurableSpace A] [Countable X] [Countable A] [MeasurableSingletonClass X]
    [MeasurableSingletonClass A] : IsMarkovKernel κ.toKernel :=
  ⟨fun p ↦ κ.isProbabilityMeasure_law p.1 p.2⟩

/-! ### The slices at a next state and their masses -/

/-- **Reward measure of a reward–transition kernel at a next state.** Let $\mathsf{p}$ be a
reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$. For a state–action
pair $(x, a)$ and a next state $x' \in \mathcal{X}$, $\mathsf{p}(\cdot, x' \mid x, a)$ is the
image under the reward coordinate of the restriction of $\mathsf{p}(\cdot \mid x, a)$ to the set
$\mathbb{R} \times \{x'\}$: the measure on $\mathbb{R}$ given on Borel sets
$B \subseteq \mathbb{R}$ by

$$\mathsf{p}(B, x' \mid x, a) = \mathsf{p}(B \times \{x'\} \mid x, a),$$

the outer measure of the set $B \times \{x'\}$ under $\mathsf{p}(\cdot \mid x, a)$. When $\{x'\}$
is measurable, $\mathbb{R} \times \{x'\}$ is the event that the next state is $x'$, and
$\mathsf{p}(B, x' \mid x, a)$ is the probability that the reward lies in $B$ and the next state
is $x'$.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.3, equation (3),
which integrates against $\mathsf{p}(dr, x' \mid x, a)$. -/
noncomputable def rewardMeasure (x : X) (a : A) (x' : X) : Measure ℝ :=
  ((κ.law x a).restrict (Prod.snd ⁻¹' {x'})).fst

/-- **Next-state masses of a reward–transition kernel.** Let $\mathsf{p}$ be a reward–transition
kernel with states $\mathcal{X}$ and actions $\mathcal{A}$. For a state–action pair $(x, a)$ and a
next state $x'$, $P(x' \mid x, a)$ is the real number

$$P(x' \mid x, a) = \mathsf{p}(\mathbb{R}, x' \mid x, a)
  = \mathsf{p}(\mathbb{R} \times \{x'\} \mid x, a),$$

the total mass of $\mathsf{p}(\cdot, x' \mid x, a)$, that is the outer measure of the set
$\mathbb{R} \times \{x'\}$ under $\mathsf{p}(\cdot \mid x, a)$. When $\{x'\}$ is measurable, this
set is the event that the next state is $x'$, and $P(x' \mid x, a)$ is its probability, the
transition probability from $(x, a)$ to $x'$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Section 2, write $P(\cdot \mid x, a)$ for the transition
kernel of their MDP; neither cited source derives it from a joint kernel. -/
noncomputable def transitionProb (x : X) (a : A) (x' : X) : ℝ :=
  (κ.rewardMeasure x a x').real univ

/-- **Conditional reward law of a reward–transition kernel.** Let $\mathsf{p}$ be a
reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$, a state–action pair
$(x, a)$ and a next state $x'$. The measure $\rho_{x,a,x'}$ on $\mathbb{R}$ is the image under the
reward coordinate of $\mathsf{p}(\cdot \mid x, a)$ restricted to the set $\mathbb{R} \times \{x'\}$
and normalized by the mass of that set,

$$\mathsf{p}(\cdot \mid x, a)\big(\,\cdot\, \cap (\mathbb{R} \times \{x'\})\big)
  \,/\, \mathsf{p}(\mathbb{R} \times \{x'\} \mid x, a),$$

where $\mathsf{p}(\cdot \mid x, a)$ gives the outer measure of a set that need not be measurable;
that is $\rho_{x,a,x'} = \mathsf{p}(\cdot, x' \mid x, a) / P(x' \mid x, a)$. When $\{x'\}$ is
measurable and $P(x' \mid x, a) > 0$, $\rho_{x,a,x'}$ is the law of the reward under
$\mathsf{p}(\cdot \mid x, a)$ conditioned on the event that the next state is $x'$. Convention:
when $P(x' \mid x, a) = 0$, $\rho_{x,a,x'}$ is the zero measure, as conditioning on a set of
measure zero gives the zero measure.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the
kernel $\mathsf{p}$; neither it nor M. G. Bellemare, W. Dabney and R. Munos, *A Distributional
Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1 defines this law. -/
noncomputable def condRewardLaw (x : X) (a : A) (x' : X) : Measure ℝ :=
  ((κ.law x a)[|Prod.snd ⁻¹' {x'}]).fst

/-- **Reward moment of a reward–transition kernel.** Let $\mathsf{p}$ be a reward–transition
kernel with states $\mathcal{X}$ and actions $\mathcal{A}$, and let $q$ be a real number. The
reward moment of order $q$ is

$$M_q = \sup_{(x, a) \in \mathcal{X} \times \mathcal{A}}
  \Bigl( \int_{\mathbb{R} \times \mathcal{X}} |r|^q \, \mathsf{p}(dr, dx' \mid x, a)
  \Bigr)^{1/q} \in [0, \infty],$$

where the powers $|r|^q$ and $(\cdot)^{1/q}$ and the integral of the nonnegative function
$|r|^q$ are taken in $[0, \infty]$, with $1/0 = 0$, and the supremum is $0$ when there is no
pair. The moment conditions take $1 \le q < \infty$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Sections 3.2 and 3.3, take the reward in a space of
distributions with bounded moments; neither cited source defines $M_q$. -/
noncomputable def rewardMoment (q : ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (a : A), eLpNorm' (fun z : ℝ × X ↦ z.1) q (κ.law x a)

/-- **Mean reward of a reward–transition kernel.** Let $\mathsf{p}$ be a reward–transition kernel
with states $\mathcal{X}$ and actions $\mathcal{A}$. The mean reward at a state–action pair
$(x, a)$ is

$$\bar r(x, a) = \int_{\mathbb{R} \times \mathcal{X}} r \, \mathsf{p}(dr, dx' \mid x, a).$$

Convention: the integral is the Bochner integral, which is $0$ when the reward $r$ is not
integrable against $\mathsf{p}(\cdot \mid x, a)$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Section 2.1, use the expected reward function
$\mathbb{E} R(x, a)$ of their random reward. -/
noncomputable def meanReward (x : X) (a : A) : ℝ :=
  ∫ z, z.1 ∂(κ.law x a)

theorem rewardMeasure_apply (x : X) (a : A) (x' : X) {B : Set ℝ} (hB : MeasurableSet B) :
    κ.rewardMeasure x a x' B = κ.law x a (B ×ˢ {x'}) := by
  rw [rewardMeasure, Measure.fst_apply hB, Measure.restrict_apply (measurable_fst hB),
    Set.prod_eq]

instance (x : X) (a : A) (x' : X) : IsFiniteMeasure (κ.rewardMeasure x a x') := by
  unfold rewardMeasure
  infer_instance

theorem rewardMeasure_univ_eq (x : X) (a : A) (x' : X) :
    κ.rewardMeasure x a x' univ = κ.law x a (Prod.snd ⁻¹' {x'}) := by
  rw [rewardMeasure, Measure.fst_univ, Measure.restrict_apply_univ]

theorem transitionProb_eq (x : X) (a : A) (x' : X) :
    κ.transitionProb x a x' = (κ.law x a).real (Prod.snd ⁻¹' {x'}) := by
  rw [transitionProb, measureReal_def, rewardMeasure_univ_eq, measureReal_def]

theorem transitionProb_nonneg (x : X) (a : A) (x' : X) : 0 ≤ κ.transitionProb x a x' :=
  measureReal_nonneg

theorem ofReal_transitionProb_ne_zero {x : X} {a : A} {x' : X}
    (h : κ.transitionProb x a x' ≠ 0) : ENNReal.ofReal (κ.transitionProb x a x') ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact lt_of_le_of_ne (κ.transitionProb_nonneg x a x') (Ne.symm h)

/-- **Total mass of the reward measures of a reward–transition kernel.** Let $\mathsf{p}$ be a
reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$. For every
state–action pair $(x, a)$ and next state $x'$, $\mathsf{p}(\cdot, x' \mid x, a)$ is a finite
measure on $\mathbb{R}$ of total mass $P(x' \mid x, a)$:

$$\mathsf{p}(\mathbb{R}, x' \mid x, a) = P(x' \mid x, a) < \infty.$$

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the
kernel $\mathsf{p}$, which does not state this result. -/
theorem rewardMeasure_univ (x : X) (a : A) (x' : X) :
    κ.rewardMeasure x a x' univ = ENNReal.ofReal (κ.transitionProb x a x') := by
  rw [transitionProb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem law_preimage_snd_singleton (x : X) (a : A) (x' : X) :
    κ.law x a (Prod.snd ⁻¹' {x'}) = ENNReal.ofReal (κ.transitionProb x a x') := by
  rw [← rewardMeasure_univ_eq, rewardMeasure_univ]

theorem law_snd_singleton [MeasurableSingletonClass X] (x : X) (a : A) (x' : X) :
    (κ.law x a).snd {x'} = ENNReal.ofReal (κ.transitionProb x a x') := by
  rw [Measure.snd_apply (measurableSet_singleton x'), law_preimage_snd_singleton]

/-- **The next-state masses of a reward–transition kernel form a stochastic MDP.** Let
$\mathsf{p}$ be a reward–transition kernel with a finite set of states $\mathcal{X}$, whose
singletons are measurable (so every subset of $\mathcal{X}$ is), and a set of actions
$\mathcal{A}$, so that each set $\mathbb{R} \times \{x'\}$ is the event that the next state is
$x'$ and $P(x' \mid x, a)$ is its probability. For every reward function
$r : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$, the Markov decision process on $\mathcal{X}$
and $\mathcal{A}$ with real entries, rewards $r(x, a)$ and the masses $P(x' \mid x, a)$ as
transition probabilities is stochastic: $0 \le P(x' \mid x, a)$ for all $x, a, x'$, and
$\sum_{x'} P(x' \mid x, a) = 1$ for all $x, a$.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the
kernel $\mathsf{p}$, and M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on
Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Section 2, for an MDP with a transition
kernel $P(\cdot \mid x, a)$; neither states this result. -/
theorem transitionProb_stochastic [Fintype X] [MeasurableSingletonClass X] (r : X → A → ℝ) :
    ({ reward := r, prob := κ.transitionProb } : MDP X A ℝ).Stochastic := by
  refine ⟨fun x a x' ↦ κ.transitionProb_nonneg x a x', fun x a ↦ ?_⟩
  have h := sum_measure_preimage_singleton (μ := κ.law x a) (f := Prod.snd) Finset.univ
    (fun y _ ↦ measurable_snd (measurableSet_singleton y))
  rw [Finset.coe_univ, Set.preimage_univ, measure_univ] at h
  simp only [transitionProb_eq, measureReal_def]
  rw [← ENNReal.toReal_sum (fun y _ ↦ measure_ne_top _ _), h, ENNReal.toReal_one]

/-! ### Conditional reward laws -/

/-- **Conditional reward laws of a reward–transition kernel as normalized slices.** Let
$\mathsf{p}$ be a reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$.
For every state–action pair $(x, a)$ and next state $x'$,

$$\rho_{x,a,x'} = \frac{\mathsf{p}(\cdot, x' \mid x, a)}{P(x' \mid x, a)},$$

as measures on $\mathbb{R}$, with the division taken in $[0, \infty]$: when
$P(x' \mid x, a) = 0$, both sides are the zero measure.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the
kernel $\mathsf{p}$, which does not state this result. -/
theorem condRewardLaw_eq_smul (x : X) (a : A) (x' : X) :
    κ.condRewardLaw x a x' =
      (ENNReal.ofReal (κ.transitionProb x a x'))⁻¹ • κ.rewardMeasure x a x' := by
  rw [condRewardLaw, ProbabilityTheory.cond, rewardMeasure, Measure.fst, Measure.fst,
    Measure.map_smul _ measurable_fst.aemeasurable, law_preimage_snd_singleton]

theorem rewardMeasure_eq_smul_condRewardLaw (x : X) (a : A) (x' : X) :
    κ.rewardMeasure x a x' =
      ENNReal.ofReal (κ.transitionProb x a x') • κ.condRewardLaw x a x' := by
  rw [condRewardLaw_eq_smul, smul_smul]
  rcases eq_or_ne (ENNReal.ofReal (κ.transitionProb x a x')) 0 with h | h
  · rw [h, zero_mul, zero_smul, ← Measure.measure_univ_eq_zero, rewardMeasure_univ, h]
  · rw [ENNReal.mul_inv_cancel h ENNReal.ofReal_ne_top, one_smul]

/-- **Conditional reward laws of a reward–transition kernel are probability measures.** Let
$\mathsf{p}$ be a reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$,
let $(x, a)$ be a state–action pair and let $x'$ be a next state with $P(x' \mid x, a) \ne 0$,
that is $P(x' \mid x, a) > 0$. Then the conditional reward law $\rho_{x,a,x'}$ is a probability
measure on $\mathbb{R}$.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the
kernel $\mathsf{p}$, which does not state this result. -/
theorem isProbabilityMeasure_condRewardLaw {x : X} {a : A} {x' : X}
    (h : κ.transitionProb x a x' ≠ 0) : IsProbabilityMeasure (κ.condRewardLaw x a x') := by
  have h0 : κ.law x a (Prod.snd ⁻¹' {x'}) ≠ 0 := by
    rw [law_preimage_snd_singleton]
    exact κ.ofReal_transitionProb_ne_zero h
  have := cond_isProbabilityMeasure (μ := κ.law x a) h0
  unfold condRewardLaw
  infer_instance

theorem condRewardLaw_real_apply (x : X) (a : A) (x' : X) (B : Set ℝ) :
    (κ.condRewardLaw x a x').real B =
      (κ.rewardMeasure x a x').real B / κ.transitionProb x a x' := by
  rw [condRewardLaw_eq_smul, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (κ.transitionProb_nonneg x a x'), measureReal_def,
    div_eq_inv_mul]

theorem condRewardLaw_eq_zero {x : X} {a : A} {x' : X} (h : κ.transitionProb x a x' = 0) :
    κ.condRewardLaw x a x' = 0 := by
  have h0 : (κ.law x a)[|Prod.snd ⁻¹' {x'}] = 0 := by
    rw [cond_eq_zero, law_preimage_snd_singleton, h, ENNReal.ofReal_zero]
    exact Or.inr rfl
  rw [condRewardLaw, h0, Measure.fst_zero]

theorem condRewardLaw_eq_condDistrib [MeasurableSingletonClass X] {x : X} {a : A} {x' : X}
    (h : κ.transitionProb x a x' ≠ 0) :
    κ.condRewardLaw x a x' = condDistrib Prod.fst Prod.snd (κ.law x a) x' := by
  have hmap : (κ.law x a).map Prod.snd {x'} = ENNReal.ofReal (κ.transitionProb x a x') := by
    rw [Measure.map_apply measurable_snd (measurableSet_singleton x'), law_preimage_snd_singleton]
  ext B hB
  rw [condDistrib_apply_of_ne_zero measurable_snd measurable_fst x'
      (hmap ▸ κ.ofReal_transitionProb_ne_zero h) B, hmap,
    Measure.map_apply (measurable_snd.prodMk measurable_fst)
      ((measurableSet_singleton x').prod hB),
    condRewardLaw_eq_smul, smul_apply, smul_eq_mul, rewardMeasure_apply _ _ _ _ hB]
  congr 2
  ext ⟨r, y⟩
  simp [and_comm]

/-! ### Reward moments and the mean reward -/

theorem eLpNorm'_le_rewardMoment (q : ℝ) (x : X) (a : A) :
    eLpNorm' (fun z : ℝ × X ↦ z.1) q (κ.law x a) ≤ κ.rewardMoment q :=
  le_iSup₂ (f := fun (y : X) (b : A) ↦ eLpNorm' (fun z : ℝ × X ↦ z.1) q (κ.law y b)) x a

theorem exists_rewardMoment_eq [Finite X] [Finite A] [Nonempty X] [Nonempty A] (q : ℝ) :
    ∃ x a, κ.rewardMoment q = eLpNorm' (fun z : ℝ × X ↦ z.1) q (κ.law x a) := by
  obtain ⟨⟨x, a⟩, h⟩ := exists_eq_ciSup_of_finite
    (f := fun p : X × A ↦ eLpNorm' (fun z : ℝ × X ↦ z.1) q (κ.law p.1 p.2))
  exact ⟨x, a,
    (iSup_prod (f := fun p : X × A ↦ eLpNorm' (fun z : ℝ × X ↦ z.1) q (κ.law p.1 p.2))).symm.trans
      h.symm⟩

/-- **Reward moments of a reward–transition kernel increase with the order.** Let
$\mathsf{p}$ be a reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$,
and let $p$ and $q$ be real numbers with $0 < p \le q$. Then $M_p \le M_q$ in $[0, \infty]$. In
particular $M_1 \le M_q$ for every $q \ge 1$, with no finiteness assumption on $M_q$; so
$M_q < \infty$ gives $M_1 \le M_q < \infty$. For each pair $(x, a)$ this is Jensen's inequality
for the probability measure $\mathsf{p}(\cdot \mid x, a)$ and the convex function
$t \mapsto t^{q/p}$ on $[0, \infty)$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Sections 3.2 and 3.3, take the reward in a space of
distributions with bounded moments; neither cited source states this result. -/
theorem rewardMoment_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    κ.rewardMoment p ≤ κ.rewardMoment q :=
  iSup₂_mono fun _ _ ↦ eLpNorm'_le_eLpNorm'_of_exponent_le hp hpq _
    measurable_fst.aestronglyMeasurable

theorem rewardMoment_one_le {q : ℝ} (hq : 1 ≤ q) : κ.rewardMoment 1 ≤ κ.rewardMoment q :=
  κ.rewardMoment_mono one_pos hq

-- At each pair, the first moment of the reward, the integral in `[0, ∞]` of `|r|`, is finite
-- exactly when the reward is integrable.
private theorem eLpNorm'_one_lt_top_iff (x : X) (a : A) :
    eLpNorm' (fun z : ℝ × X ↦ z.1) 1 (κ.law x a) < ∞ ↔
      Integrable (fun z : ℝ × X ↦ z.1) (κ.law x a) := by
  have he : eLpNorm (fun z : ℝ × X ↦ z.1) 1 (κ.law x a) =
      eLpNorm' (fun z : ℝ × X ↦ z.1) 1 (κ.law x a) := by
    rw [eLpNorm_eq_eLpNorm' one_ne_zero ENNReal.one_ne_top measurable_fst.aestronglyMeasurable,
      ENNReal.toReal_one]
  rw [← memLp_one_iff_integrable, memLp_iff, he]

theorem integrable_fst_of_rewardMoment_one_lt_top (h : κ.rewardMoment 1 < ∞) (x : X) (a : A) :
    Integrable (fun z : ℝ × X ↦ z.1) (κ.law x a) :=
  (κ.eLpNorm'_one_lt_top_iff x a).1 ((κ.eLpNorm'_le_rewardMoment 1 x a).trans_lt h)

/-- **Finite first reward moment of a reward–transition kernel.** Let $\mathsf{p}$ be a
reward–transition kernel with a finite set of states $\mathcal{X}$ and a finite set of actions
$\mathcal{A}$. Then $M_1 < \infty$ if and only if, for every state–action pair $(x, a)$, the
reward $r$ is integrable against $\mathsf{p}(\cdot \mid x, a)$. So when $M_1 < \infty$ the mean
reward $\bar r(x, a) = \int r \, \mathsf{p}(dr, dx' \mid x, a)$ is the integral of an integrable
function at every pair, and when $M_1 = \infty$ the reward is not integrable at some pair.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Section 2.1, for the expected reward function; neither
cited source states this result. -/
theorem rewardMoment_one_lt_top_iff [Finite X] [Finite A] :
    κ.rewardMoment 1 < ∞ ↔ ∀ x a, Integrable (fun z : ℝ × X ↦ z.1) (κ.law x a) := by
  refine ⟨κ.integrable_fst_of_rewardMoment_one_lt_top, fun h ↦ ?_⟩
  cases nonempty_fintype X
  cases nonempty_fintype A
  have hsup : κ.rewardMoment 1 ≤
      Finset.univ.sup fun p : X × A ↦ eLpNorm' (fun z : ℝ × X ↦ z.1) 1 (κ.law p.1 p.2) :=
    iSup₂_le fun x a ↦ Finset.le_sup (f := fun p : X × A ↦
      eLpNorm' (fun z : ℝ × X ↦ z.1) 1 (κ.law p.1 p.2)) (Finset.mem_univ (x, a))
  refine hsup.trans_lt ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun p _ ↦ ?_)
  exact (κ.eLpNorm'_one_lt_top_iff p.1 p.2).2 (h p.1 p.2)

-- Cauchy laws with a positive scale have an infinite first absolute moment: on `(R, ∞)`, for
-- `R` large, the integrand `|t|` times the density is at least a positive multiple of `1 / t`.
private theorem not_integrable_id_cauchyMeasure (x₀ : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    ¬ Integrable (fun t : ℝ ↦ t) (cauchyMeasure x₀ s) := by
  rw [cauchyMeasure_of_scale_ne_zero x₀ hs, integrable_withDensity_iff (measurable_cauchyPDF x₀ s)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  intro h
  have hs0 : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  set R : ℝ := max 1 (|x₀| + s) with hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  set c : ℝ := s / (5 * Real.pi) with hc
  have hc0 : 0 < c := div_pos hs0 (by positivity)
  have hbound : ∀ t ∈ Ioi R, ‖c * t ^ (-1 : ℝ)‖ ≤ ‖t * (cauchyPDF x₀ s t).toReal‖ := by
    intro t ht
    have ht0 : 0 < t := hR0.trans ht
    have htx : |x₀| + s < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos x₀ hs t).le, cauchyPDFReal_def,
      Real.rpow_neg_one]
    have hpos : 0 < (t - x₀) ^ 2 + (s : ℝ) ^ 2 := by positivity
    have hle : (t - x₀) ^ 2 + (s : ℝ) ^ 2 ≤ 5 * t ^ 2 := by
      have h1 : |t - x₀| ≤ 2 * t := by
        calc |t - x₀| ≤ |t| + |x₀| := abs_sub _ _
        _ = t + |x₀| := by rw [abs_of_pos ht0]
        _ ≤ 2 * t := by linarith [abs_nonneg x₀]
      have h2 : (s : ℝ) ≤ t := by linarith [abs_nonneg x₀]
      have h3 : (t - x₀) ^ 2 ≤ (2 * t) ^ 2 := by
        rw [← sq_abs (t - x₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 : (s : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0.le h2 2
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hinv : (5 * t ^ 2)⁻¹ ≤ ((t - x₀) ^ 2 + (s : ℝ) ^ 2)⁻¹ := inv_anti₀ hpos hle
    calc s / (5 * Real.pi) * t⁻¹ = t * (Real.pi⁻¹ * s * (5 * t ^ 2)⁻¹) := by
          field_simp
      _ ≤ t * (Real.pi⁻¹ * s * ((t - x₀) ^ 2 + (s : ℝ) ^ 2)⁻¹) := by gcongr
  have h1 : IntegrableOn (fun t : ℝ ↦ c * t ^ (-1 : ℝ)) (Ioi R) := by
    refine Integrable.mono' h.norm.integrableOn ?_ ?_
    · exact (by fun_prop : Measurable fun t : ℝ ↦ c * t ^ (-1 : ℝ)).aestronglyMeasurable
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbound)
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi R) := by
    have h3 : IntegrableOn (fun t : ℝ ↦ c⁻¹ * (c * t ^ (-1 : ℝ))) (Ioi R) := h1.const_mul c⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul] using h3
  exact lt_irrefl _ ((integrableOn_Ioi_rpow_iff hR0).mp h2)

/-- **Cauchy rewards give a reward–transition kernel an infinite first moment.** Let
$\mathsf{p}$ be a reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$,
and let $(x, a)$ be a state–action pair at which the reward has a Cauchy law: the reward marginal
$B \mapsto \mathsf{p}(B \times \mathcal{X} \mid x, a)$ is the Cauchy distribution with location
$x_0 \in \mathbb{R}$ and scale $s > 0$, of density
$t \mapsto s / \bigl(\pi ((t - x_0)^2 + s^2)\bigr)$. Then $M_1 = \infty$, the reward $r$ is not
integrable against $\mathsf{p}(\cdot \mid x, a)$, so the integral
$\int r \, \mathsf{p}(dr, dx' \mid x, a)$ is undefined, and $\bar r(x, a) = 0$, the default
value of the Bochner integral that defines it.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 2.1, for the
kernel $\mathsf{p}$; neither it nor M. G. Bellemare, W. Dabney and R. Munos, *A Distributional
Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1 states this result. -/
theorem rewardMoment_one_eq_top_of_fst_eq_cauchyMeasure {x : X} {a : A} {x₀ : ℝ} {s : ℝ≥0}
    (hs : s ≠ 0) (h : (κ.law x a).fst = cauchyMeasure x₀ s) :
    κ.rewardMoment 1 = ∞ ∧ ¬ Integrable (fun z : ℝ × X ↦ z.1) (κ.law x a) ∧
      κ.meanReward x a = 0 := by
  have hint : ¬ Integrable (fun z : ℝ × X ↦ z.1) (κ.law x a) := by
    intro hi
    refine not_integrable_id_cauchyMeasure x₀ hs ?_
    rw [← h, Measure.fst, integrable_map_measure (g := fun t : ℝ ↦ t) aestronglyMeasurable_id
      measurable_fst.aemeasurable]
    exact hi
  refine ⟨top_unique ?_, hint, integral_undef hint⟩
  have htop : eLpNorm' (fun z : ℝ × X ↦ z.1) 1 (κ.law x a) = ∞ := by
    by_contra hne
    exact hint ((κ.eLpNorm'_one_lt_top_iff x a).1 (lt_top_iff_ne_top.2 hne))
  exact htop ▸ κ.eLpNorm'_le_rewardMoment 1 x a

/-! ### Product kernels -/

theorem rewardMeasure_eq_of_law_eq_prod [MeasurableSingletonClass X] {x : X} {a : A}
    {ν : Measure ℝ} (h : κ.law x a = ν.prod (κ.law x a).snd) (x' : X) :
    κ.rewardMeasure x a x' = ENNReal.ofReal (κ.transitionProb x a x') • ν := by
  ext B hB
  rw [rewardMeasure_apply _ _ _ _ hB, smul_apply, smul_eq_mul]
  conv_lhs => rw [h]
  rw [Measure.prod_prod, law_snd_singleton, mul_comm]

theorem condRewardLaw_eq_of_law_eq_prod [MeasurableSingletonClass X] {x : X} {a : A}
    {ν : Measure ℝ} (h : κ.law x a = ν.prod (κ.law x a).snd) {x' : X}
    (hx' : κ.transitionProb x a x' ≠ 0) : κ.condRewardLaw x a x' = ν := by
  rw [condRewardLaw_eq_smul, κ.rewardMeasure_eq_of_law_eq_prod h, smul_smul,
    ENNReal.inv_mul_cancel (κ.ofReal_transitionProb_ne_zero hx') ENNReal.ofReal_ne_top, one_smul]

/-- **A reward law that depends on the next state rules out a product kernel.** Let $\mathsf{p}$
be a reward–transition kernel whose set of states $\mathcal{X}$ has measurable singletons, let
$(x, a)$ be a state–action pair, and let $x_1, x_2$ be next states with $P(x_1 \mid x, a) \ne 0$,
$P(x_2 \mid x, a) \ne 0$ and $\rho_{x,a,x_1} \ne \rho_{x,a,x_2}$. Then for no measure $\nu$ on
$\mathbb{R}$ is $\mathsf{p}(\cdot \mid x, a) = \nu \otimes P(\cdot \mid x, a)$, where
$P(\cdot \mid x, a)$ is the next-state law $T \mapsto \mathsf{p}(\mathbb{R} \times T \mid x, a)$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.3, for the independence of the reward and the
transition; neither cited source states this result. -/
theorem law_ne_prod_of_condRewardLaw_ne [MeasurableSingletonClass X] {x : X} {a : A}
    {x₁ x₂ : X} (h₁ : κ.transitionProb x a x₁ ≠ 0) (h₂ : κ.transitionProb x a x₂ ≠ 0)
    (hne : κ.condRewardLaw x a x₁ ≠ κ.condRewardLaw x a x₂) (ν : Measure ℝ) :
    κ.law x a ≠ ν.prod (κ.law x a).snd := by
  intro h
  exact hne ((κ.condRewardLaw_eq_of_law_eq_prod h h₁).trans
    (κ.condRewardLaw_eq_of_law_eq_prod h h₂).symm)

/-- **Product reward–transition kernels.** Let $\mathsf{p}$ be a reward–transition kernel with a
finite set of states $\mathcal{X}$ whose singletons are measurable (so every subset of
$\mathcal{X}$ is), let $(x, a)$ be a state–action pair, let $P(\cdot \mid x, a)$ be the
next-state law $T \mapsto \mathsf{p}(\mathbb{R} \times T \mid x, a)$ on $\mathcal{X}$, of masses
$P(x' \mid x, a)$, and let $\nu$ be a measure on $\mathbb{R}$. Then
$\mathsf{p}(\cdot \mid x, a) = \nu \otimes P(\cdot \mid x, a)$, so that the reward has law $\nu$
and is independent of the next state, if and only if $\rho_{x,a,x'} = \nu$ for every next state
$x'$ with $P(x' \mid x, a) > 0$. In particular, for a product kernel the conditional reward law
given each such next state is the law of the reward.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.3, assume that the reward is independent of the
transition, which is the product form; neither cited source states the characterization. -/
theorem law_eq_prod_iff [Finite X] [MeasurableSingletonClass X] (x : X) (a : A)
    (ν : Measure ℝ) :
    κ.law x a = ν.prod (κ.law x a).snd ↔
      ∀ x', κ.transitionProb x a x' ≠ 0 → κ.condRewardLaw x a x' = ν := by
  refine ⟨fun h x' hx' ↦ κ.condRewardLaw_eq_of_law_eq_prod h hx', fun h ↦ ?_⟩
  cases nonempty_fintype X
  classical
  -- Every slice is a multiple of `ν`: `p(·, x' | x, a) = P(x' | x, a) • ν`.
  have hslice : ∀ x', κ.rewardMeasure x a x' = ENNReal.ofReal (κ.transitionProb x a x') • ν := by
    intro x'
    by_cases hx' : κ.transitionProb x a x' = 0
    · rw [hx', ENNReal.ofReal_zero, zero_smul, ← Measure.measure_univ_eq_zero,
        rewardMeasure_univ, hx', ENNReal.ofReal_zero]
    · rw [rewardMeasure_eq_smul_condRewardLaw, h x' hx']
  -- Some next state has positive probability, so `ν` is a conditional reward law.
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, κ.transitionProb x a x₀ ≠ 0 := by
    by_contra hall
    have hzero : ∀ x₀, κ.transitionProb x a x₀ = 0 := fun x₀ ↦ by
      by_contra hx₀
      exact hall ⟨x₀, hx₀⟩
    have hsum := (κ.transitionProb_stochastic (fun _ _ ↦ 0)).2 x a
    simp only [hzero, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  have : IsProbabilityMeasure ν := h x₀ hx₀ ▸ κ.isProbabilityMeasure_condRewardLaw hx₀
  refine (Measure.prod_eq fun B T hB hT ↦ ?_).symm
  have hBT : κ.law x a (B ×ˢ T) =
      ∑ x' ∈ T.toFinset, κ.law x a (B ×ˢ {x'}) := by
    rw [← measure_biUnion_finset]
    · congr 1
      ext ⟨r, y⟩
      simp
    · intro i _ j _ hij
      exact Set.disjoint_prod.2 (Or.inr (Set.disjoint_singleton.2 hij))
    · exact fun x' _ ↦ hB.prod (measurableSet_singleton x')
  have hT' : (κ.law x a).snd T = ∑ x' ∈ T.toFinset, ENNReal.ofReal (κ.transitionProb x a x') := by
    have hcoe : (κ.law x a).snd T = (κ.law x a).snd (↑T.toFinset) := by rw [Set.coe_toFinset]
    rw [hcoe, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun x' _ ↦ κ.law_snd_singleton x a x'
  rw [hBT, hT', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [← rewardMeasure_apply _ _ _ _ hB, hslice, smul_apply, smul_eq_mul, mul_comm]

/-- **Reward independent of the next state in a reward–transition kernel.** Let $\mathsf{p}$ be
a reward–transition kernel with a finite set of states $\mathcal{X}$ whose singletons are
measurable, and let $(x, a)$ be a state–action pair. Under $\mathsf{p}(\cdot \mid x, a)$, the
reward and the next state, the two coordinates of $\mathbb{R} \times \mathcal{X}$, are
independent random variables if and only if, for every next state $x'$ with
$P(x' \mid x, a) > 0$, the conditional reward law $\rho_{x,a,x'}$ is the law of the reward, the
marginal $B \mapsto \mathsf{p}(B \times \mathcal{X} \mid x, a)$.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.3, assume that the reward is independent of the
transition; neither cited source states this characterization. -/
theorem indepFun_fst_snd_iff [Finite X] [MeasurableSingletonClass X] (x : X) (a : A) :
    IndepFun Prod.fst Prod.snd (κ.law x a) ↔
      ∀ x', κ.transitionProb x a x' ≠ 0 → κ.condRewardLaw x a x' = (κ.law x a).fst := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, ← law_eq_prod_iff]
  have hid : (fun z : ℝ × X ↦ (z.1, z.2)) = id := rfl
  rw [hid, Measure.map_id]
  rfl

end RewardTransitionKernel

end Cslib.Algorithms.Lean.MarkovDecision
