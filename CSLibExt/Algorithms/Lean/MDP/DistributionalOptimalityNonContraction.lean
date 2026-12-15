/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MaximalWasserstein
public import CSLibExt.Algorithms.Lean.MDP.ReturnDistributionGreedy
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Distributional optimality operators are not contractions

In the undiscounted model with terminal actions, no distributional Bellman optimality operator of
Bellemare, Dabney and Munos's two-state example is a non-expansion in the maximal
1-Wasserstein metric, whatever its greedy selection rule, and so none is a contraction.

## Main definitions

* `TerminalMDP S A`: an MDP with terminal actions, whose kernel draws a reward together
  with a next state or the end of the episode.
* `TerminalMDP.IsTerminal`: a state–action pair after which the episode ends.
* `TerminalMDP.rewardMeasure`: the reward measure of one outcome.
* `TerminalMDP.bellmanOne`: the undiscounted distributional Bellman operator of a stochastic
  policy.
* `TerminalMDP.optimalityOperator`: the operator of a selection rule, which is a distributional
  Bellman optimality operator when the rule is greedy.
* `TerminalMDP.twoPointLaw`, `TerminalMDP.twoStateExample`, `TerminalMDP.optimalReturns` and
  `TerminalMDP.perturbedReturns`: the example and its two return-distribution functions.

## Main statements

* `TerminalMDP.optimalityOperator_not_nonexpansive`: for every greedy selection rule, the
  optimality operator fixes `Z*`, sends `Z` to `δ₀` at `x₁`, and moves the two functions from
  maximal 1-Wasserstein distance `2ε` to distance `1`; for `ε < 1/2` it is neither a
  non-expansion nor a contraction.

## Implementation notes

The outcome set, the states together with the end of the episode, is `S ⊕ Unit`, with the end of
the episode `Sum.inr ()`. In the example the states `x₁, x₂` and the actions `a₁, a₂` are
`0, 1 : Fin 2`. The operator is a sum of convolutions of measures on `ℝ` (Mathlib's
`MeasureTheory.Measure.conv`); `TerminalMDP.bellmanOne_apply` gives its value on a Borel set as
the integral formula of the page.

## References

* [M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
  Learning* (§3.4, Definition 2, p. 4; Proposition 1 and Figure 2,
  p. 5)][bellemare2017distributional]
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open scoped ENNReal NNReal MeasureTheory

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **MDP with terminal actions.** Let $\mathcal{X}$ be a set of states carrying a
$\sigma$-algebra and $\mathcal{A}$ a set of actions, write $\dagger$ for the end of an episode, and
give $\mathcal{X} \cup \{\dagger\}$ the $\sigma$-algebra of the disjoint union and
$\mathbb{R} \times (\mathcal{X} \cup \{\dagger\})$ the product of it with the Borel sets of
$\mathbb{R}$. An MDP with terminal actions assigns to each state–action pair $(x, a)$ a probability
measure $\mathsf{q}(\cdot \mid x, a)$ on $\mathbb{R} \times (\mathcal{X} \cup \{\dagger\})$: a
reward together with either a next state or the outcome $\dagger$, which ends the episode.

In Lean the outcome set $\mathcal{X} \cup \{\dagger\}$ is `S ⊕ Unit`, with $\dagger$ the outcome
`Sum.inr ()` and a next state $x'$ the outcome `Sum.inl x'`. The model takes $\mathcal{X}$ and
$\mathcal{A}$ finite and nonempty; the definition needs none of this, and each result states what
it uses.

Source: introduced here, for the undiscounted example of
[M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*
(§3.4, Proposition 1 and Figure 2, p. 5)][bellemare2017distributional], whose actions at $x_2$ are
terminal. -/
structure TerminalMDP (S A : Type*) [MeasurableSpace S] where
  /-- The law $\mathsf{q}(\cdot \mid x, a)$ of the reward and the outcome, for each state–action
  pair $(x, a)$. -/
  law : S → A → ProbabilityMeasure (ℝ × (S ⊕ Unit))

namespace TerminalMDP

open Simplex ReturnDistribution

variable {S A : Type*} [MeasurableSpace S]

/-- **Reward measure of an outcome.** Let $\mathsf{q}$ be an MDP with terminal actions, $(x, a)$
a state–action pair and $o \in \mathcal{X} \cup \{\dagger\}$ an outcome. The reward measure of
$o$ at $(x, a)$ is the measure $B \mapsto \mathsf{q}(B \times \{o\} \mid x, a)$ on the Borel sets
of $\mathbb{R}$: the restriction of $\mathsf{q}(\cdot \mid x, a)$ to $\mathbb{R} \times \{o\}$,
projected to the reward coordinate. It is a finite measure of total mass
$\mathsf{q}(\mathbb{R} \times \{o\} \mid x, a)$.

Source: introduced here; the undiscounted operator's formula writes
$\mathsf{q}(dr \times \{x'\} \mid x, a)$ for it. -/
noncomputable def rewardMeasure (M : TerminalMDP S A) (x : S) (a : A) (o : S ⊕ Unit) :
    Measure ℝ :=
  ((M.law x a : Measure (ℝ × (S ⊕ Unit))).restrict (Set.univ ×ˢ {o})).map Prod.fst

/-- **Terminal state–action pair.** Let $\mathsf{q}$ be an MDP with terminal actions. A
state–action pair $(x, a)$ is terminal when
$\mathsf{q}(\mathbb{R} \times \{\dagger\} \mid x, a) = 1$: the episode ends after it with
probability one.

Source: introduced here; [M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective
on Reinforcement Learning* (§3.4, the paragraph after Proposition 1,
p. 5)][bellemare2017distributional] calls both actions of its example at $x_2$ terminal. -/
def IsTerminal (M : TerminalMDP S A) (x : S) (a : A) : Prop :=
  (M.law x a : Measure (ℝ × (S ⊕ Unit))) (Set.univ ×ˢ {Sum.inr ()}) = 1

instance instIsFiniteMeasureRewardMeasure (M : TerminalMDP S A) (x : S) (a : A)
    (o : S ⊕ Unit) : IsFiniteMeasure (M.rewardMeasure x a o) := by
  unfold rewardMeasure
  infer_instance

private theorem measurableSet_singleton_sum [MeasurableSingletonClass S] (o : S ⊕ Unit) :
    MeasurableSet ({o} : Set (S ⊕ Unit)) := by
  rcases o with x | u
  · simpa [image_singleton] using
      (measurableSet_inl_image (s := ({x} : Set S)) (β := Unit)).2 (measurableSet_singleton x)
  · simpa [image_singleton] using
      (measurableSet_inr_image (s := ({u} : Set Unit)) (α := S)).2 (measurableSet_singleton u)

-- On a Borel set `B`, the reward measure of `o` is `q(B × {o} | x, a)`.
theorem rewardMeasure_apply (M : TerminalMDP S A) (x : S) (a : A) (o : S ⊕ Unit) {B : Set ℝ}
    (hB : MeasurableSet B) :
    M.rewardMeasure x a o B = (M.law x a : Measure (ℝ × (S ⊕ Unit))) (B ×ˢ {o}) := by
  rw [rewardMeasure, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB)]
  congr 1
  ext p
  simp [and_comm]

-- The reward measures of all outcomes have total mass one.
private theorem rewardMeasure_inr_univ_add_sum [Fintype S] [MeasurableSingletonClass S]
    (M : TerminalMDP S A) (x : S) (a : A) :
    M.rewardMeasure x a (Sum.inr ()) Set.univ +
      ∑ x', M.rewardMeasure x a (Sum.inl x') Set.univ = 1 := by
  have h := sum_measure_preimage_singleton (μ := (M.law x a : Measure (ℝ × (S ⊕ Unit))))
    (Finset.univ : Finset (S ⊕ Unit)) (f := Prod.snd)
    (fun o _ => measurable_snd (measurableSet_singleton_sum o))
  rw [Fintype.sum_sum_type] at h
  simp only [Finset.coe_univ, Set.preimage_univ, measure_univ] at h
  simp only [M.rewardMeasure_apply x a _ MeasurableSet.univ]
  have e : ∀ o : S ⊕ Unit, (Prod.snd ⁻¹' {o} : Set (ℝ × (S ⊕ Unit))) = Set.univ ×ˢ {o} := by
    intro o
    ext p
    simp
  simp only [e, Finset.univ_unique, Finset.sum_singleton] at h
  rw [add_comm]
  convert h using 2

-- The measure that `bellmanOne` assigns to each pair has total mass one.
theorem isProbabilityMeasure_bellman [Fintype S] [MeasurableSingletonClass S] [Fintype A]
    (M : TerminalMDP S A) (π : StochasticPolicy S A) (η : ReturnDistribution S A) (x : S)
    (a : A) :
    IsProbabilityMeasure (M.rewardMeasure x a (Sum.inr ()) +
      ∑ x', ∑ a', ENNReal.ofReal (π.prob x' a') •
        (M.rewardMeasure x a (Sum.inl x') ∗ (η x' a' : Measure ℝ))) := by
  constructor
  have hconv : ∀ x' a', (M.rewardMeasure x a (Sum.inl x') ∗ (η x' a' : Measure ℝ)) Set.univ =
      M.rewardMeasure x a (Sum.inl x') Set.univ := by
    intro x' a'
    rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ,
      ← univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := ((η x' a' : ProbabilityMeasure ℝ) : Measure ℝ)), mul_one]
  have hπ : ∀ x', ∑ a', ENNReal.ofReal (π.prob x' a') = 1 := by
    intro x'
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a' _ => π.prob_nonneg x' a'), π.sum_prob,
      ENNReal.ofReal_one]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, hconv, ← Finset.sum_mul, hπ, one_mul]
  exact M.rewardMeasure_inr_univ_add_sum x a

/-- **Undiscounted distributional Bellman operator.** Let $\mathsf{q}$ be an MDP with terminal
actions on finite sets $\mathcal{X}$ of states, whose singletons are measurable, and $\mathcal{A}$
of actions, let $\pi$ be a stochastic policy and $\eta$ a return-distribution function. For
$(x, a) \in \mathcal{X} \times \mathcal{A}$,
$$(\mathcal{T}^\pi_1 \eta)^{(x,a)} = \mathsf{q}(\cdot \times \{\dagger\} \mid x, a) +
\sum_{(x', a') \in \mathcal{X} \times \mathcal{A}} \pi(a' \mid x') \,
\bigl(\mathsf{q}(\cdot \times \{x'\} \mid x, a) * \eta^{(x', a')}\bigr),$$
a probability measure on $\mathbb{R}$, where $\rho * \nu$ is the convolution of finite measures on
$\mathbb{R}$, the image of $\rho \otimes \nu$ under $(r, t) \mapsto r + t$. On a Borel set $B$
this is
$$(\mathcal{T}^\pi_1 \eta)^{(x,a)}(B) = \mathsf{q}(B \times \{\dagger\} \mid x, a) +
\sum_{(x', a') \in \mathcal{X} \times \mathcal{A}} \pi(a' \mid x') \int_{\mathbb{R}}
(f_r)_\# \eta^{(x', a')}(B) \, \mathsf{q}(dr \times \{x'\} \mid x, a)$$
where $f_r(t) = r + t$ and $(f_r)_\#$ is the law of the shifted variable:
the return is the reward when the episode ends, and otherwise the reward plus a return drawn
from $\eta$ at the next state and an action drawn from $\pi$ there.

In Lean $\pi(a' \mid x')$ is `π.prob x' a'`, entered as a weight through `ENNReal.ofReal`, and
`bellmanOne_apply` gives the formula on Borel sets.

Source: introduced here, for the undiscounted model of [M. G. Bellemare, W. Dabney and R. Munos,
*A Distributional Perspective on Reinforcement Learning* (§3.4, Proposition 1,
p. 5)][bellemare2017distributional]; their operator $\mathcal{T}^\pi$ of §3.3 (p. 3) is
discounted and has no terminal actions. -/
noncomputable def bellmanOne [Fintype S] [MeasurableSingletonClass S] [Fintype A]
    (M : TerminalMDP S A) (π : StochasticPolicy S A) (η : ReturnDistribution S A) :
    ReturnDistribution S A := fun x a =>
  ⟨M.rewardMeasure x a (Sum.inr ()) +
      ∑ x', ∑ a', ENNReal.ofReal (π.prob x' a') •
        (M.rewardMeasure x a (Sum.inl x') ∗ (η x' a' : Measure ℝ)),
    M.isProbabilityMeasure_bellman π η x a⟩

-- On a Borel set, `bellmanOne` is the integral formula of its docstring.
theorem bellmanOne_apply [Fintype S] [MeasurableSingletonClass S] [Fintype A]
    (M : TerminalMDP S A) (π : StochasticPolicy S A) (η : ReturnDistribution S A) (x : S)
    (a : A) {B : Set ℝ} (hB : MeasurableSet B) :
    (M.bellmanOne π η x a : Measure ℝ) B =
      (M.law x a : Measure (ℝ × (S ⊕ Unit))) (B ×ˢ {Sum.inr ()}) +
        ∑ x', ∑ a', ENNReal.ofReal (π.prob x' a') *
          ∫⁻ r, ((η x' a' : Measure ℝ).map (fun t => r + t)) B
            ∂(M.rewardMeasure x a (Sum.inl x')) := by
  change (M.rewardMeasure x a (Sum.inr ()) + _) B = _
  rw [add_apply, M.rewardMeasure_apply x a _ hB, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.conv, Measure.map_apply measurable_add hB,
    Measure.prod_apply (measurable_add hB)]
  congr 1
  refine lintegral_congr fun r => ?_
  rw [Measure.map_apply (measurable_const_add r) hB]
  rfl

/-- **Distributional Bellman optimality operator of a selection rule.** Let $\mathsf{q}$ be an
MDP with terminal actions on finite sets of states, whose singletons are measurable, and of
actions, and let $\eta \mapsto \pi_\eta$ assign a stochastic policy to each return-distribution
function. Its operator is $\mathcal{T}\eta = \mathcal{T}^{\pi_\eta}_1 \eta$. When the rule is
greedy, that is, $\pi_\eta$ is a greedy policy for $\eta$ (its average of the means of $\eta$ is
their maximum at every state) for every $\eta$ in
$\mathscr{P}_1(\mathbb{R})^{\mathcal{X} \times \mathcal{A}}$, the return-distribution functions
whose components have finite first absolute moments, $\mathcal{T}$ is a distributional Bellman
optimality operator.

Source: [M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning* (§3.4, p. 4)][bellemare2017distributional], which defines a distributional Bellman
optimality operator as one that implements a greedy selection rule, for their discounted
operator. -/
noncomputable def optimalityOperator [Fintype S] [MeasurableSingletonClass S] [Fintype A]
    (M : TerminalMDP S A) (sel : ReturnDistribution S A → StochasticPolicy S A)
    (η : ReturnDistribution S A) : ReturnDistribution S A :=
  M.bellmanOne (sel η) η

-- When the law at `(x, a)` is a point mass at `(r, o₀)`, the reward measure of `o` is `δ_r` at
-- `o₀` and `0` elsewhere.
theorem rewardMeasure_of_law_eq_dirac [MeasurableSingletonClass S] [DecidableEq S]
    {M : TerminalMDP S A} {x : S} {a : A} {r : ℝ} {o₀ : S ⊕ Unit}
    (h : M.law x a = diracProba (r, o₀)) (o : S ⊕ Unit) :
    M.rewardMeasure x a o = if o = o₀ then Measure.dirac r else 0 := by
  classical
  rw [rewardMeasure, h, diracProba, ProbabilityMeasure.coe_mk,
    restrict_dirac' (MeasurableSet.univ.prod (measurableSet_singleton_sum o))]
  by_cases ho : o = o₀
  · subst ho
    simp [Measure.map_dirac' measurable_fst]
  · have : (r, o₀) ∉ (Set.univ ×ˢ {o} : Set (ℝ × (S ⊕ Unit))) := by
      simp [Ne.symm ho]
    simp [ho, this]

-- When the law at `(x, a)` is the image of `ν` under `r ↦ (r, o₀)`, the reward measure of `o`
-- is `ν` at `o₀` and `0` elsewhere.
theorem rewardMeasure_of_law_eq_map [MeasurableSingletonClass S] [DecidableEq S]
    {M : TerminalMDP S A} {x : S} {a : A} {ν : ProbabilityMeasure ℝ} {o₀ : S ⊕ Unit}
    (h : (M.law x a : Measure (ℝ × (S ⊕ Unit))) =
      (ν : Measure ℝ).map (fun r => (r, o₀))) (o : S ⊕ Unit) :
    M.rewardMeasure x a o = if o = o₀ then (ν : Measure ℝ) else 0 := by
  have hg : Measurable (fun r : ℝ => (r, o₀)) := by fun_prop
  rw [rewardMeasure, h,
    Measure.restrict_map hg (MeasurableSet.univ.prod (measurableSet_singleton_sum o)),
    Measure.map_map measurable_fst hg]
  by_cases ho : o = o₀
  · subst ho
    have : (fun r : ℝ => (r, o)) ⁻¹' (Set.univ ×ˢ {o}) = Set.univ := by ext; simp
    rw [this, Measure.restrict_univ, ite_eq_left rfl]
    exact Measure.map_id
  · have : (fun r : ℝ => (r, o₀)) ⁻¹' (Set.univ ×ˢ {o}) = ∅ := by ext; simp [Ne.symm ho]
    rw [this, Measure.restrict_empty, Measure.map_zero, ite_eq_right ho]

/-! ### The example -/

/-- **A symmetric two-point law.** For $c \in \mathbb{R}$, the law
$\nu_c = \frac12 \delta_{c-1} + \frac12 \delta_{c+1}$ on $\mathbb{R}$, which puts mass $\frac12$
at each of $c - 1$ and $c + 1$.

Source: introduced here; [M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective
on Reinforcement Learning* (Figure 2, p. 5)][bellemare2017distributional] writes $\varepsilon \pm 1$
for $\nu_\varepsilon$ and $-\varepsilon \pm 1$ for $\nu_{-\varepsilon}$. -/
noncomputable def twoPointLaw (c : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac (c - 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (c + 1), by
    constructor
    simp [ENNReal.inv_two_add_inv_two]⟩

-- The measure underlying `twoPointLaw c`.
theorem coe_twoPointLaw (c : ℝ) : (twoPointLaw c : Measure ℝ) =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (c - 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (c + 1) := rfl

/-- **The two-state example of Bellemare, Dabney and Munos.** For $\varepsilon \in \mathbb{R}$,
the MDP with terminal actions with states $x_1, x_2$ and actions $a_1, a_2$ in which, from $x_1$,
both actions give reward $0$ and lead to $x_2$; at $x_2$, action $a_1$ gives reward $0$ and action
$a_2$ gives reward $1 + \varepsilon$ or $-1 + \varepsilon$ with probability $\frac12$ each; and
both actions at $x_2$ are terminal. That is,
$\mathsf{q}(\cdot \mid x_1, a) = \delta_{(0, x_2)}$ for both actions $a$,
$\mathsf{q}(\cdot \mid x_2, a_1) = \delta_{(0, \dagger)}$, and
$\mathsf{q}(\cdot \mid x_2, a_2)$ is the image of $\nu_\varepsilon$ under
$r \mapsto (r, \dagger)$.

In Lean $x_1, x_2$ and $a_1, a_2$ are `0, 1 : Fin 2`.

Source: [M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning* (§3.4, the paragraph after Proposition 1, and Figure 2,
p. 5)][bellemare2017distributional], which describes the transitions and rewards without the
formal model, with a single transition from $x_1$; the two actions at $x_1$, which share it, are
the page's modelling. -/
noncomputable def twoStateExample (ε : ℝ) : TerminalMDP (Fin 2) (Fin 2) where
  law x a :=
    if x = 0 then diracProba (0, Sum.inl 1)
    else if a = 0 then diracProba (0, Sum.inr ())
    else (twoPointLaw ε).map (f := fun r => (r, (Sum.inr () : Fin 2 ⊕ Unit)))

/-- **The fixed point of the example.** For $\varepsilon \in \mathbb{R}$, the return-distribution
function $Z^*$ on the states and actions of the two-state example with
$Z^*(x_2, a_1) = \delta_0$, $Z^*(x_2, a_2) = \nu_\varepsilon$ and $Z^*(x_1, a) = \nu_\varepsilon$
for both actions $a$.

In Lean $x_1, x_2$ and $a_1, a_2$ are `0, 1 : Fin 2`.

Source: [M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning* (Figure 2, p. 5)][bellemare2017distributional], its row $Z^*$. -/
noncomputable def optimalReturns (ε : ℝ) : ReturnDistribution (Fin 2) (Fin 2) :=
  fun x a => if x = 1 ∧ a = 0 then diracProba 0 else twoPointLaw ε

/-- **The perturbed return-distribution function of the example.** For
$\varepsilon \in \mathbb{R}$, the return-distribution function $Z$ on the states and actions of
the two-state example that agrees with $Z^*$ except $Z(x_2, a_2) = \nu_{-\varepsilon}$:
$Z(x_2, a_1) = \delta_0$, $Z(x_2, a_2) = \nu_{-\varepsilon}$ and $Z(x_1, a) = \nu_\varepsilon$
for both actions $a$.

In Lean $x_1, x_2$ and $a_1, a_2$ are `0, 1 : Fin 2`.

Source: [M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning* (Figure 2, p. 5)][bellemare2017distributional], its row $Z$. -/
noncomputable def perturbedReturns (ε : ℝ) : ReturnDistribution (Fin 2) (Fin 2) :=
  fun x a => if x = 1 ∧ a = 0 then diracProba 0 else if x = 1 then twoPointLaw (-ε)
    else twoPointLaw ε

-- Both actions at `x₂` are terminal.
theorem twoStateExample_isTerminal (ε : ℝ) (a : Fin 2) : (twoStateExample ε).IsTerminal 1 a := by
  unfold IsTerminal
  rw [← rewardMeasure_apply _ _ _ _ MeasurableSet.univ]
  fin_cases a
  · rw [rewardMeasure_of_law_eq_dirac (r := 0) (o₀ := Sum.inr ()) (by simp [twoStateExample])]
    simp
  · rw [rewardMeasure_of_law_eq_map (ν := twoPointLaw ε) (o₀ := Sum.inr ())
      (by simp [twoStateExample])]
    simp

private theorem example_bellman_one_zero (ε : ℝ) (π : StochasticPolicy (Fin 2) (Fin 2))
    (η : ReturnDistribution (Fin 2) (Fin 2)) :
    (twoStateExample ε).bellmanOne π η 1 0 = diracProba 0 := by
  have hr := rewardMeasure_of_law_eq_dirac (M := twoStateExample ε) (x := 1) (a := 0)
    (r := 0) (o₀ := Sum.inr ()) (by simp [twoStateExample])
  apply Subtype.ext
  change (twoStateExample ε).rewardMeasure 1 0 (Sum.inr ()) + _ = Measure.dirac 0
  simp [hr]

private theorem example_bellman_one_one (ε : ℝ) (π : StochasticPolicy (Fin 2) (Fin 2))
    (η : ReturnDistribution (Fin 2) (Fin 2)) :
    (twoStateExample ε).bellmanOne π η 1 1 = twoPointLaw ε := by
  have hr := rewardMeasure_of_law_eq_map (M := twoStateExample ε) (x := 1) (a := 1)
    (ν := twoPointLaw ε) (o₀ := Sum.inr ()) (by simp [twoStateExample])
  apply Subtype.ext
  change (twoStateExample ε).rewardMeasure 1 1 (Sum.inr ()) + _ = (twoPointLaw ε : Measure ℝ)
  simp [hr]

private theorem example_bellman_zero (ε : ℝ) (π : StochasticPolicy (Fin 2) (Fin 2))
    (η : ReturnDistribution (Fin 2) (Fin 2)) (a : Fin 2) :
    ((twoStateExample ε).bellmanOne π η 0 a : Measure ℝ) =
      ENNReal.ofReal (π.prob 1 0) • (η 1 0 : Measure ℝ) +
        ENNReal.ofReal (π.prob 1 1) • (η 1 1 : Measure ℝ) := by
  have hr := rewardMeasure_of_law_eq_dirac (M := twoStateExample ε) (x := 0) (a := a)
    (r := 0) (o₀ := Sum.inl 1) (by simp [twoStateExample])
  change (twoStateExample ε).rewardMeasure 0 a (Sum.inr ()) + _ = _
  simp [hr, Fin.sum_univ_two]

private theorem integrable_twoPointLaw (c : ℝ) :
    Integrable (id : ℝ → ℝ) (twoPointLaw c : Measure ℝ) := by
  rw [coe_twoPointLaw]
  exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private theorem integral_twoPointLaw (c : ℝ) : ∫ t, t ∂(twoPointLaw c : Measure ℝ) = c := by
  rw [coe_twoPointLaw, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem integrable_diracProba (r : ℝ) :
    Integrable (id : ℝ → ℝ) (diracProba r : Measure ℝ) :=
  integrable_dirac (by simp)

private theorem hasFiniteMoment_optimalReturns (ε : ℝ) :
    (optimalReturns ε).HasFiniteMoment 1 := by
  rw [ReturnDistribution.hasFiniteMoment_one_iff]
  intro x a
  unfold optimalReturns
  split_ifs
  · exact integrable_diracProba 0
  · exact integrable_twoPointLaw ε

private theorem hasFiniteMoment_perturbedReturns (ε : ℝ) :
    (perturbedReturns ε).HasFiniteMoment 1 := by
  rw [ReturnDistribution.hasFiniteMoment_one_iff]
  intro x a
  unfold perturbedReturns
  split_ifs
  · exact integrable_diracProba 0
  · exact integrable_twoPointLaw (-ε)
  · exact integrable_twoPointLaw ε

-- Every greedy policy for `Z*` plays `a₂` at `x₂`.
private theorem greedy_optimal {ε : ℝ} (hε : 0 < ε) {π : StochasticPolicy (Fin 2) (Fin 2)}
    (hπ : π ∈ (optimalReturns ε).greedyPolicies) : π.prob 1 0 = 0 ∧ π.prob 1 1 = 1 := by
  have h0 : π.prob 1 0 = 0 := by
    by_contra hne
    have he := ((ReturnDistribution.mem_greedyPolicies_iff _ _).1 hπ 1 0 hne)
    have hle := Finset.le_sup' ((optimalReturns ε).mean 1) (Finset.mem_univ (1 : Fin 2))
    rw [← he] at hle
    simp only [ReturnDistribution.mean, optimalReturns] at hle
    simp [diracProba, integral_twoPointLaw] at hle
    linarith
  refine ⟨h0, ?_⟩
  have hs := π.sum_prob 1
  rw [Fin.sum_univ_two, h0, zero_add] at hs
  exact hs

-- Every greedy policy for `Z` plays `a₁` at `x₂`.
private theorem greedy_perturbed {ε : ℝ} (hε : 0 < ε) {π : StochasticPolicy (Fin 2) (Fin 2)}
    (hπ : π ∈ (perturbedReturns ε).greedyPolicies) : π.prob 1 0 = 1 ∧ π.prob 1 1 = 0 := by
  have h1 : π.prob 1 1 = 0 := by
    by_contra hne
    have he := ((ReturnDistribution.mem_greedyPolicies_iff _ _).1 hπ 1 1 hne)
    have hle := Finset.le_sup' ((perturbedReturns ε).mean 1) (Finset.mem_univ (0 : Fin 2))
    rw [← he] at hle
    simp only [ReturnDistribution.mean, perturbedReturns] at hle
    simp [diracProba, integral_twoPointLaw] at hle
    linarith
  refine ⟨?_, h1⟩
  have hs := π.sum_prob 1
  rw [Fin.sum_univ_two, h1, add_zero] at hs
  exact hs

private theorem lintegral_twoPointLaw (c : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t ∂(twoPointLaw c : Measure ℝ) = 2⁻¹ * f (c - 1) + 2⁻¹ * f (c + 1) := by
  rw [coe_twoPointLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

private theorem half_ofReal (x : ℝ) :
    (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (x / 2) := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul' (by norm_num), mul_comm, ENNReal.ofReal_inv_of_pos
    (by norm_num), ENNReal.ofReal_ofNat]

-- Shifting by `2ε` couples `ν_{-ε}` with `ν_ε` at cost `2ε`, and no coupling costs less.
private theorem wasserstein_twoPointLaw {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    wasserstein 1 (twoPointLaw (-ε)) (twoPointLaw ε) = ENNReal.ofReal (2 * ε) := by
  apply le_antisymm
  · have hg : Measurable (fun t : ℝ => (t, t + 2 * ε)) := by fun_prop
    set γ : ProbabilityMeasure (ℝ × ℝ) := (twoPointLaw (-ε)).map (f := fun t => (t, t + 2 * ε))
    have hγ : (γ : Measure (ℝ × ℝ)) = (twoPointLaw (-ε) : Measure ℝ).map
        (fun t => (t, t + 2 * ε)) := ProbabilityMeasure.toMeasure_map _
    have hc : IsCoupling (twoPointLaw (-ε)) (twoPointLaw ε) γ := by
      constructor
      · rw [hγ, Measure.map_map measurable_fst hg]
        exact Measure.map_id.symm
      · rw [hγ, Measure.map_map measurable_snd hg]
        change _ = (twoPointLaw (-ε) : Measure ℝ).map (fun t => t + 2 * ε)
        have hm : Measurable (fun t : ℝ => t + 2 * ε) := by fun_prop
        rw [coe_twoPointLaw, coe_twoPointLaw, Measure.map_add _ _ hm, Measure.map_smul,
          Measure.map_smul, Measure.map_dirac' hm, Measure.map_dirac' hm]
        · congr 3 <;> ring
        all_goals exact hm.aemeasurable
    refine (wasserstein_le_of_isCoupling zero_le_one hc).trans_eq ?_
    rw [hγ, lintegral_map (by fun_prop) hg]
    have hd : ∀ t : ℝ, edist (t, t + 2 * ε).1 (t, t + 2 * ε).2 ^ (1 : ℝ) =
        ENNReal.ofReal (2 * ε) := by
      intro t
      rw [ENNReal.rpow_one, edist_dist, Real.dist_eq]
      congr 1
      rw [show t - (t + 2 * ε) = -(2 * ε) by ring, abs_neg, abs_of_nonneg (by linarith)]
    simp only [hd, lintegral_const, measure_univ, mul_one, div_one, ENNReal.rpow_one]
  · have hlip : LipschitzWith 1 (fun t : ℝ => Real.toNNReal (t + 2)) := by
      have h := Real.lipschitzWith_toNNReal.comp (isometry_add_right (2 : ℝ)).lipschitzWith
      rw [mul_one] at h
      exact h
    have h := lintegral_le_add_mul_wasserstein_one hlip (twoPointLaw ε) (twoPointLaw (-ε))
    rw [lintegral_twoPointLaw, lintegral_twoPointLaw] at h
    simp only [ENNReal.coe_one, one_mul] at h
    rw [wasserstein_comm]
    have e1 : (2⁻¹ : ℝ≥0∞) * ((ε - 1 + 2).toNNReal : ℝ≥0∞) +
        2⁻¹ * ((ε + 1 + 2).toNNReal : ℝ≥0∞) =
          ENNReal.ofReal (2 - ε) + ENNReal.ofReal (2 * ε) := by
      change 2⁻¹ * ENNReal.ofReal (ε - 1 + 2) + 2⁻¹ * ENNReal.ofReal (ε + 1 + 2) = _
      simp only [half_ofReal]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith)
        (by linarith)]
      congr 1
      ring
    have e2 : (2⁻¹ : ℝ≥0∞) * ((-ε - 1 + 2).toNNReal : ℝ≥0∞) +
        2⁻¹ * ((-ε + 1 + 2).toNNReal : ℝ≥0∞) = ENNReal.ofReal (2 - ε) := by
      change 2⁻¹ * ENNReal.ofReal (-ε - 1 + 2) + 2⁻¹ * ENNReal.ofReal (-ε + 1 + 2) = _
      simp only [half_ofReal]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    rw [e1, e2] at h
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h

-- The only coupling of `δ₀` with `ν_ε` is the product, of cost `½|ε - 1| + ½|ε + 1| = 1`.
private theorem wasserstein_dirac_twoPointLaw {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    wasserstein 1 (diracProba 0) (twoPointLaw ε) = 1 := by
  have hcost : ∫⁻ t, ‖t‖ₑ ∂(twoPointLaw ε : Measure ℝ) = 1 := by
    rw [lintegral_twoPointLaw, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, half_ofReal,
      half_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity),
      abs_of_nonpos (by linarith : ε - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ ε + 1)]
    rw [show -(ε - 1) / 2 + (ε + 1) / 2 = 1 by ring, ENNReal.ofReal_one]
  apply le_antisymm
  · refine (wasserstein_le_of_isCoupling zero_le_one
      (isCoupling_prod (diracProba 0) (twoPointLaw ε))).trans_eq ?_
    rw [ProbabilityMeasure.toMeasure_prod, diracProba, ProbabilityMeasure.coe_mk,
      Measure.dirac_prod, lintegral_map (by fun_prop) (by fun_prop)]
    simp only [ENNReal.rpow_one, div_one, edist_zero_left]
    exact hcost
  · have h := lintegral_le_add_mul_wasserstein_one lipschitzWith_one_nnNorm (twoPointLaw ε)
      (diracProba 0)
    simp only [ENNReal.coe_one, one_mul, ← eNorm_eq_nnNorm] at h
    rw [hcost, diracProba, ProbabilityMeasure.coe_mk, lintegral_dirac, eNorm_zero, zero_add] at h
    rwa [wasserstein_comm]

/-- **Distributional optimality operators are not contractions.** Fix
$\varepsilon \in (0, 1)$ and let $\nu_c = \frac12 \delta_{c-1} + \frac12 \delta_{c+1}$ for
$c \in \mathbb{R}$. In Bellemare, Dabney and Munos's example, an MDP with terminal actions with
states $x_1, x_2$ and actions $a_1, a_2$, from $x_1$ both actions give reward $0$ and lead to
$x_2$, and at $x_2$ action $a_1$ gives reward $0$, action $a_2$ gives reward $1 + \varepsilon$ or
$-1 + \varepsilon$ with probability $\frac12$ each, and both actions are terminal. Let $Z^*$ be
the return-distribution function with $Z^*(x_2, a_1) = \delta_0$,
$Z^*(x_2, a_2) = \nu_\varepsilon$ and $Z^*(x_1, \cdot) = \nu_\varepsilon$, and let $Z$ agree
with $Z^*$ except $Z(x_2, a_2) = \nu_{-\varepsilon}$. Let $\eta \mapsto \pi_\eta$ be a greedy
selection rule: it assigns to each return-distribution function $\eta$ a stochastic policy
$\pi_\eta$, which is a greedy policy for $\eta$ whenever every component of $\eta$ has a finite
first absolute moment;
and let $\mathcal{T}\eta = \mathcal{T}^{\pi_\eta}_1 \eta$ be its distributional Bellman
optimality operator, with $\mathcal{T}^\pi_1$ the undiscounted distributional Bellman operator.
Then $\mathcal{T} Z^* = Z^*$, $(\mathcal{T}Z)(x_1, a) = \delta_0$ for both actions $a$, and, with
$\bar d_1$ the maximal Wasserstein metric of order $1$,
$$\bar d_1(Z, Z^*) = 2\varepsilon, \qquad \bar d_1(\mathcal{T}Z, \mathcal{T}Z^*) =
\tfrac12 |1 - \varepsilon| + \tfrac12 |1 + \varepsilon| = 1.$$
If moreover $\varepsilon < \frac12$, then
$\bar d_1(\mathcal{T}Z, \mathcal{T}Z^*) > \bar d_1(Z, Z^*)$. So $\mathcal{T}$ is not a
non-expansion in $\bar d_1$: it is not true that
$\bar d_1(\mathcal{T}\eta, \mathcal{T}\mu) \le \bar d_1(\eta, \mu)$ for all return-distribution
functions $\eta, \mu$ whose components have finite first absolute moments; and so it is not a
contraction: no $\gamma \in [0, 1)$ gives
$\bar d_1(\mathcal{T}\eta, \mathcal{T}\mu) \le \gamma \, \bar d_1(\eta, \mu)$ for all such
$\eta, \mu$.

In Lean $x_1, x_2$ and $a_1, a_2$ are `0, 1 : Fin 2`, the distances lie in $[0, \infty]$, and
$\gamma$ ranges over $[0, \infty]$.

Source: [M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning* (§3.4, Proposition 1 and the paragraph after it, and Figure 2,
p. 5)][bellemare2017distributional], stated there for a sufficiently small $\varepsilon$ and with
a single transition from $x_1$; the two actions at $x_1$ are the page's modelling, and the value
$1$ of the second distance and the threshold $\varepsilon < \frac12$ are derived here. -/
theorem optimalityOperator_not_nonexpansive {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (sel : ReturnDistribution (Fin 2) (Fin 2) → StochasticPolicy (Fin 2) (Fin 2))
    (hsel : ∀ η : ReturnDistribution (Fin 2) (Fin 2), η.HasFiniteMoment 1 →
      sel η ∈ η.greedyPolicies) :
    (twoStateExample ε).optimalityOperator sel (optimalReturns ε) = optimalReturns ε ∧
      (∀ a, (twoStateExample ε).optimalityOperator sel (perturbedReturns ε) 0 a =
        diracProba 0) ∧
      maximalWasserstein 1 (perturbedReturns ε) (optimalReturns ε) = ENNReal.ofReal (2 * ε) ∧
      maximalWasserstein 1 ((twoStateExample ε).optimalityOperator sel (perturbedReturns ε))
          ((twoStateExample ε).optimalityOperator sel (optimalReturns ε)) =
        ENNReal.ofReal (|1 - ε| / 2 + |1 + ε| / 2) ∧
      |1 - ε| / 2 + |1 + ε| / 2 = 1 ∧
      (ε < 1 / 2 →
        maximalWasserstein 1 (perturbedReturns ε) (optimalReturns ε) <
          maximalWasserstein 1 ((twoStateExample ε).optimalityOperator sel (perturbedReturns ε))
            ((twoStateExample ε).optimalityOperator sel (optimalReturns ε)) ∧
        ¬ (∀ η μ : ReturnDistribution (Fin 2) (Fin 2), η.HasFiniteMoment 1 →
          μ.HasFiniteMoment 1 →
            maximalWasserstein 1 ((twoStateExample ε).optimalityOperator sel η)
              ((twoStateExample ε).optimalityOperator sel μ) ≤ maximalWasserstein 1 η μ) ∧
        ¬ ∃ γ : ℝ≥0∞, γ < 1 ∧ ∀ η μ : ReturnDistribution (Fin 2) (Fin 2),
          η.HasFiniteMoment 1 → μ.HasFiniteMoment 1 →
            maximalWasserstein 1 ((twoStateExample ε).optimalityOperator sel η)
              ((twoStateExample ε).optimalityOperator sel μ) ≤ γ * maximalWasserstein 1 η μ) := by
  obtain ⟨hs0, hs1⟩ := greedy_optimal hε0 (hsel _ (hasFiniteMoment_optimalReturns ε))
  obtain ⟨hp0, hp1⟩ := greedy_perturbed hε0 (hsel _ (hasFiniteMoment_perturbedReturns ε))
  have hT0 : ∀ a, (twoStateExample ε).optimalityOperator sel (optimalReturns ε) 0 a =
      optimalReturns ε 0 a := by
    intro a
    apply ProbabilityMeasure.toMeasure_injective
    rw [optimalityOperator, example_bellman_zero, hs0, hs1]
    simp [optimalReturns]
  have hT10 : (twoStateExample ε).optimalityOperator sel (optimalReturns ε) 1 0 =
      optimalReturns ε 1 0 :=
    (example_bellman_one_zero ε _ _).trans (by simp [optimalReturns])
  have hT11 : (twoStateExample ε).optimalityOperator sel (optimalReturns ε) 1 1 =
      optimalReturns ε 1 1 :=
    (example_bellman_one_one ε _ _).trans (by simp [optimalReturns])
  have hTs : (twoStateExample ε).optimalityOperator sel (optimalReturns ε) =
      optimalReturns ε := by
    funext x a
    fin_cases x
    · exact hT0 a
    · fin_cases a
      · exact hT10
      · exact hT11
  have hTp : ∀ a, (twoStateExample ε).optimalityOperator sel (perturbedReturns ε) 0 a =
      diracProba 0 := by
    intro a
    apply ProbabilityMeasure.toMeasure_injective
    rw [optimalityOperator, example_bellman_zero, hp0, hp1]
    simp [perturbedReturns]
  have habs : |1 - ε| / 2 + |1 + ε| / 2 = 1 := by
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    ring
  have hd1 : maximalWasserstein 1 (perturbedReturns ε) (optimalReturns ε) =
      ENNReal.ofReal (2 * ε) := by
    apply le_antisymm
    · refine iSup₂_le fun x a => ?_
      fin_cases x <;> fin_cases a <;>
        simp [perturbedReturns, optimalReturns, wasserstein_self one_pos,
          wasserstein_twoPointLaw hε0.le hε1.le]
    · have h := wasserstein_le_maximalWasserstein 1 (perturbedReturns ε) (optimalReturns ε) 1 1
      simpa [perturbedReturns, optimalReturns, wasserstein_twoPointLaw hε0.le hε1.le] using h
  have hd2 : maximalWasserstein 1
      ((twoStateExample ε).optimalityOperator sel (perturbedReturns ε))
      ((twoStateExample ε).optimalityOperator sel (optimalReturns ε)) = 1 := by
    rw [hTs]
    apply le_antisymm
    · refine iSup₂_le ?_
      rw [Fin.forall_fin_two]
      refine ⟨fun a => ?_, ?_⟩
      · simp [hTp, optimalReturns, wasserstein_dirac_twoPointLaw hε0.le hε1.le]
      · rw [Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · rw [show (twoStateExample ε).optimalityOperator sel (perturbedReturns ε) 1 0 =
            diracProba 0 from example_bellman_one_zero ε _ _]
          simp [optimalReturns, wasserstein_self one_pos]
        · rw [show (twoStateExample ε).optimalityOperator sel (perturbedReturns ε) 1 1 =
            twoPointLaw ε from example_bellman_one_one ε _ _]
          simp [optimalReturns, wasserstein_self one_pos]
    · have h := wasserstein_le_maximalWasserstein 1
        ((twoStateExample ε).optimalityOperator sel (perturbedReturns ε)) (optimalReturns ε) 0 0
      rw [hTp] at h
      simpa [optimalReturns, wasserstein_dirac_twoPointLaw hε0.le hε1.le] using h
  refine ⟨hTs, hTp, hd1, by rw [hd2, habs, ENNReal.ofReal_one], habs, fun h => ?_⟩
  have hlt : maximalWasserstein 1 (perturbedReturns ε) (optimalReturns ε) <
      maximalWasserstein 1 ((twoStateExample ε).optimalityOperator sel (perturbedReturns ε))
        ((twoStateExample ε).optimalityOperator sel (optimalReturns ε)) := by
    rw [hd1, hd2]
    exact ENNReal.ofReal_lt_one.2 (by linarith)
  refine ⟨hlt, fun hne => ?_, fun ⟨γ, hγ, hc⟩ => ?_⟩
  · exact (hne _ _ (hasFiniteMoment_perturbedReturns ε) (hasFiniteMoment_optimalReturns ε)).not_gt
      hlt
  · have h' := hc _ _ (hasFiniteMoment_perturbedReturns ε) (hasFiniteMoment_optimalReturns ε)
    exact (h'.trans (mul_le_of_le_one_left bot_le hγ.le)).not_gt hlt

end TerminalMDP

end Cslib.Algorithms.Lean.MarkovDecision
