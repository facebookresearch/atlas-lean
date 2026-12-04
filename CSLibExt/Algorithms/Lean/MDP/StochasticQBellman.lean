/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SimulationLemmaQ

/-!
# The Q-function Bellman operator of a stochastic policy

For a finite Markov decision process `M : MDP S A ℝ`, a discount `γ` and a stationary stochastic
policy `π : StochasticPolicy S A`, this file defines two maps on Q-functions `Q : S × A → ℝ`:

* `StochasticPolicy.expect`: the average `(𝔼_π Q)(x) = ∑ a, π(a | x) Q(x, a)` of `Q(x, ·)` under
  `π(· | x)`, a function on states;
* `stochQBellman`: the Bellman operator `T^π Q = r + γ P^π Q`, where the reward `r` is read as the
  Q-function `(x, a) ↦ r(x, a)` and `P^π Q = stateActionKernel M π *ᵥ Q` is the product of the
  matrix `P^π((x, a), (x', a')) = P(x' | x, a) π(a' | x')` on state-action pairs
  (`stateActionKernel`, from `CSLibExt.Algorithms.Lean.MDP.SimulationLemmaQ`) and the vector `Q`.

The main result, `stateActionKernel_mulVec_apply`, gives the two forms of `P^π Q`:
`(P^π Q)(x, a) = ∑ x', ∑ a', P(x' | x, a) π(a' | x') Q(x', a') = ∑ x', P(x' | x, a) (𝔼_π Q)(x')`.
When `M` is stochastic, `stateActionKernel_mem` shows that `P^π` is a row-stochastic matrix: its
entries are nonnegative and each of its rows sums to `1`. A bridge lemma, `stochQBellman_apply`,
writes `(T^π Q)(x, a)` as the action value `qValue M γ (𝔼_π Q) x a` of the state function
`𝔼_π Q`.

Neither the definitions nor `stateActionKernel_mulVec_apply` need the transition values to be
stochastic, the discount to lie in `[0, 1)` or the states and actions to be nonempty. Norms and
inequalities of Q-functions are Mathlib's: `‖Q‖` is the sup norm (`Pi.norm_def`), the maximum of
`|Q (x, a)|` when `S` and `A` are nonempty, the Q-function equal to `1` everywhere is `1`, and
`Q ≤ Q'` holds at every pair.

The definitions follow R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and
Efficient Off-Policy Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2: Section 1 defines
`P^π` and `T^π`, and Section 2 writes `𝔼_π Q`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix

variable {S A : Type*}

namespace StochasticPolicy

/-- **Policy average of a Q-function.** Let $A$ be a finite set of actions and $\pi$ a stochastic
policy, which gives each state $x$ a probability vector $\pi(\cdot \mid x)$ on $A$. The average of
a Q-function $Q : S \times A \to \mathbb{R}$ under $\pi$ is the function on states
$(\mathbb{E}_\pi Q)(x) = \sum_{a \in A} \pi(a \mid x)\, Q(x, a)$.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient
Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29
(NIPS 2016), arXiv:1606.02647v2, Section 2, which writes
$\mathbb{E}_\pi Q(x, \cdot) = \sum_a \pi(a \mid x)\, Q(x, a)$. -/
def expect [Fintype A] (π : StochasticPolicy S A) (Q : S × A → ℝ) (x : S) : ℝ :=
  ∑ a, π.prob x a * Q (x, a)

end StochasticPolicy

variable [Fintype S] [Fintype A]

/-- **Bellman operator of a stochastic policy on Q-functions.** Let $M$ be a Markov decision
process with finitely many states $S$ and actions $A$, real rewards $r(x, a)$ and real transition
values $P(x' \mid x, a)$, which need not be nonnegative or sum to $1$, let $\gamma$ be a real
number and let $\pi$ be a stochastic policy. The operator sends a Q-function
$Q : S \times A \to \mathbb{R}$ to the Q-function $T^\pi Q = r + \gamma P^\pi Q$. Here the reward
is the Q-function $(x, a) \mapsto r(x, a)$, and $P^\pi Q$ is the product of the matrix $P^\pi$ on
state–action pairs with entries $P^\pi((x, a), (x', a')) = P(x' \mid x, a)\, \pi(a' \mid x')$
(`stateActionKernel`) and the vector $Q$:
$(P^\pi Q)(x, a) = \sum_{x' \in S} \sum_{a' \in A} P(x' \mid x, a)\, \pi(a' \mid x')\, Q(x', a')$.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient
Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29
(NIPS 2016), arXiv:1606.02647v2, Section 1, which defines $P^\pi$ by this double sum, reads the
reward as a Q-function and sets $T^\pi Q = r + \gamma P^\pi Q$. -/
def stochQBellman (M : MDP S A ℝ) (γ : ℝ) (π : StochasticPolicy S A) (Q : S × A → ℝ) :
    S × A → ℝ :=
  Function.uncurry M.reward + γ • (stateActionKernel M π *ᵥ Q)

/-- **Two forms of the state–action transition operator of a stochastic policy.** Let $M$ be a
Markov decision process with finitely many states $S$ and actions $A$ and real transition
values $P(x' \mid x, a)$, and let $\pi$ be a stochastic policy. For every Q-function
$Q : S \times A \to \mathbb{R}$ and every pair $(x, a)$, the product $P^\pi Q$ of the matrix
$P^\pi((x, a), (x', a')) = P(x' \mid x, a)\, \pi(a' \mid x')$ (`stateActionKernel`) and the
vector $Q$ satisfies
$(P^\pi Q)(x, a) = \sum_{x' \in S} \sum_{a' \in A} P(x' \mid x, a)\, \pi(a' \mid x')\, Q(x', a')$
and $(P^\pi Q)(x, a) = \sum_{x' \in S} P(x' \mid x, a)\, (\mathbb{E}_\pi Q)(x')$, where
$(\mathbb{E}_\pi Q)(x') = \sum_{a'} \pi(a' \mid x')\, Q(x', a')$.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient
Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29
(NIPS 2016), arXiv:1606.02647v2: Section 1 defines $P^\pi$ by the first double sum, and Section 2
writes $\mathbb{E}_\pi Q$. The source does not state the second form. -/
theorem stateActionKernel_mulVec_apply (M : MDP S A ℝ) (π : StochasticPolicy S A)
    (Q : S × A → ℝ) (x : S) (a : A) :
    (stateActionKernel M π *ᵥ Q) (x, a) =
        ∑ x', ∑ a', M.prob x a x' * π.prob x' a' * Q (x', a') ∧
      (stateActionKernel M π *ᵥ Q) (x, a) = ∑ x', M.prob x a x' * π.expect Q x' := by
  have h : (stateActionKernel M π *ᵥ Q) (x, a) =
      ∑ x', ∑ a', M.prob x a x' * π.prob x' a' * Q (x', a') := by
    simp only [mulVec, dotProduct, stateActionKernel, Fintype.sum_prod_type]
  refine ⟨h, h.trans (Finset.sum_congr rfl fun x' _ => ?_)⟩
  simp only [StochasticPolicy.expect, Finset.mul_sum, mul_assoc]

-- `T^π Q` at a pair is the action value of the state function `𝔼_π Q`:
-- `(T^π Q)(x, a) = r(x, a) + γ ∑ x', P(x' | x, a) (𝔼_π Q)(x')`.
theorem stochQBellman_apply (M : MDP S A ℝ) (γ : ℝ) (π : StochasticPolicy S A)
    (Q : S × A → ℝ) (x : S) (a : A) :
    stochQBellman M γ π Q (x, a) = qValue M γ (π.expect Q) x a := by
  rw [stochQBellman, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.uncurry_apply_pair,
    (stateActionKernel_mulVec_apply M π Q x a).2, qValue]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
