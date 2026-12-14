/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.ReturnDistribution

/-!
# Greedy policies for a return-distribution function

A stochastic policy is greedy for a return-distribution function `η` when, in every state, its
average of the means `m(η)(x, a)` over the actions is their maximum. Bellemare, Dabney and Munos
(2017) use the greedy policies to define the distributional Bellman optimality operators.

## Main definitions

* `ReturnDistribution.greedyPolicies η`: the set `𝒢_η` of greedy policies for `η`.

## Main statements

* `ReturnDistribution.mem_greedyPolicies_iff`: a policy is greedy exactly when, at every state, it
  puts positive probability only on actions of maximal mean.
* `ReturnDistribution.exists_ofDet_mem_greedyPolicies`: some deterministic policy is greedy.

## References

* M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
  Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.4, Definition 2.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution

open Simplex

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- **Greedy policies for a return-distribution function.** Let $\mathcal{X}$ be a set of states,
not necessarily finite or nonempty, and $\mathcal{A}$ a finite nonempty set of actions, and let
$\eta$ be a return-distribution function with mean vector $m(\eta)$ (the Bochner mean, $0$ at a law
without a finite first moment). The set of greedy policies for $\eta$ is the set of stochastic
policies
$\mathcal{G}_\eta = \{\pi : \sum_{a \in \mathcal{A}} \pi(a \mid x)\, m(\eta)(x, a) =
\max_{a' \in \mathcal{A}} m(\eta)(x, a') \text{ for every } x \in \mathcal{X}\}$.

In Lean $m(\eta)(x, a)$ is `η.mean x a`, the Bochner integral of the identity under $\eta(x, a)$,
which is the expectation of $\eta(x, a)$ when that law has a finite first absolute moment
(`HasFiniteMoment 1`) and is $0$ otherwise; the maximum is `Finset.univ.sup'`. The equivalent
description by supports is `mem_greedyPolicies_iff`, and `exists_ofDet_mem_greedyPolicies` gives
a deterministic greedy policy. The source's setting, value distributions with bounded moments
(Section 3.2) and, in its Theorem 1, a finite set of actions, is a special case.

Source: M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
Learning*, ICML 2017, arXiv:1707.06887v1, Section 3.4, Definition 2 (p. 4): "A greedy policy
$\pi$ for $Z \in \mathcal{Z}$ maximizes the expectation of $Z$. The set of greedy policies for $Z$
is $\mathcal{G}_Z := \{\pi : \sum_a \pi(a \mid x) \mathbb{E} Z(x, a) = \max_{a' \in \mathcal{A}}
\mathbb{E} Z(x, a')\}$." -/
def greedyPolicies (η : ReturnDistribution S A) : Set (StochasticPolicy S A) :=
  {π | ∀ x, ∑ a, π.prob x a * η.mean x a = univ.sup' univ_nonempty (η.mean x)}

/-- **Greedy policies put their mass on the actions of maximal mean.** Let $\mathcal{X}$ be a set
of states, $\mathcal{A}$ a finite nonempty set of actions, $\eta$ a return-distribution function
with mean vector $m(\eta)$ and $\pi$ a stochastic policy. Then $\pi \in \mathcal{G}_\eta$ if and
only if, for every state $x$ and action $a$ with $\pi(a \mid x) > 0$,
$m(\eta)(x, a) = \max_{a' \in \mathcal{A}} m(\eta)(x, a')$: each $\pi(\cdot \mid x)$ is
supported on $\arg\max_a m(\eta)(x, a)$. In particular, a policy that at every state is supported
on actions attaining the maximum there, such as any mixture of tied maximizing actions, is greedy.

In Lean the condition reads `π.prob x a ≠ 0 → η.mean x a = univ.sup' univ_nonempty (η.mean x)`. -/
theorem mem_greedyPolicies_iff (η : ReturnDistribution S A) (π : StochasticPolicy S A) :
    π ∈ η.greedyPolicies ↔
      ∀ x a, π.prob x a ≠ 0 → η.mean x a = univ.sup' univ_nonempty (η.mean x) := by
  constructor
  · intro h x a ha
    set M := univ.sup' univ_nonempty (η.mean x)
    -- The gaps `π(b | x) (M - m(x, b))` are nonnegative and sum to `0`.
    have hsum : ∑ b, π.prob x b * (M - η.mean x b) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, π.sum_prob, one_mul]
      rw [h x, sub_self]
    have hnn : ∀ b ∈ (univ : Finset A), 0 ≤ π.prob x b * (M - η.mean x b) := fun b _ =>
      mul_nonneg (π.prob_nonneg x b) (sub_nonneg.2 (le_sup' (η.mean x) (mem_univ b)))
    have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 hsum a (mem_univ a)
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 ha
    · linarith
  · intro h x
    calc ∑ a, π.prob x a * η.mean x a
        = ∑ a, π.prob x a * univ.sup' univ_nonempty (η.mean x) :=
          sum_congr rfl fun a _ => by
            by_cases ha : π.prob x a = 0
            · rw [ha, zero_mul, zero_mul]
            · rw [h x a ha]
      _ = univ.sup' univ_nonempty (η.mean x) := by rw [← sum_mul, π.sum_prob, one_mul]

/-- **A deterministic greedy policy exists.** Let $\mathcal{X}$ be a set of states, $\mathcal{A}$
a finite nonempty set of actions and $\eta$ a return-distribution function with mean vector
$m(\eta)$. Then there is a map $\sigma : \mathcal{X} \to \mathcal{A}$ with
$m(\eta)(x, \sigma(x)) = \max_{a \in \mathcal{A}} m(\eta)(x, a)$ for every state $x$, and the
deterministic policy that takes $\sigma(x)$ in each state $x$ is greedy for $\eta$; in particular
$\mathcal{G}_\eta$ is nonempty.

In Lean the deterministic policy is `StochasticPolicy.ofDet σ`. -/
theorem exists_ofDet_mem_greedyPolicies (η : ReturnDistribution S A) :
    ∃ σ : S → A, (∀ x, η.mean x (σ x) = univ.sup' univ_nonempty (η.mean x)) ∧
      StochasticPolicy.ofDet σ ∈ η.greedyPolicies := by
  classical
  choose σ hσ using fun x : S => exists_mem_eq_sup' univ_nonempty (η.mean x)
  refine ⟨σ, fun x => (hσ x).2.symm, (mem_greedyPolicies_iff η _).2 fun x a ha => ?_⟩
  rw [StochasticPolicy.ofDet_prob] at ha
  split_ifs at ha with h
  · rw [h]
    exact (hσ x).2.symm
  · exact absurd rfl ha

end Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
