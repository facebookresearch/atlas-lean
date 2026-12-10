/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Optimality of deterministic stationary policies among history-dependent policies

For a finite discounted Markov decision process, this module compares the discounted value of a
history-dependent randomized policy (`HistoryPolicy.discountedValue`, the series of discounted
expected stage rewards under the trajectory laws `HistoryPolicy.law`) with the optimal value
`optimalValue`, the fixed point of the Bellman optimality operator.

## Main results

* `HistoryPolicy.sum_range_discountedReward_add_le_valueIteration`: over a horizon `N`, the
  discounted expected rewards of a history-dependent randomized policy, plus `γ ^ N` times the
  expected terminal value `W`, are at most `N` steps of value iteration from `W`.
* `HistoryPolicy.discountedValue_le_optimalValue`: no history-dependent randomized policy has a
  larger value than `optimalValue`, from any initial state.
* `HistoryPolicy.discountedValue_ofStationary_eq_optimalValue` and
  `HistoryPolicy.discountedValue_ofStationary_greedy`: a deterministic stationary policy greedy
  for `optimalValue` attains it from every initial state.
* `HistoryPolicy.isGreatest_discountedValue`: `optimalValue` is the greatest value function of a
  history-dependent randomized policy, and every deterministic stationary policy greedy for it
  attains it in every state.
* `HistoryPolicy.exists_randomized_discountedValue_lt_optimalValue`: an example, not in the
  source, of a randomized policy whose value is below the optimal value.

The upper bound is proved by induction on the horizon, using at each stage that no action value
exceeds the Bellman update, and then by the convergence of value iteration, which follows from
the contraction of the Bellman operator. The source defines the optimal value as a supremum over
all policies; `isGreatest_discountedValue` shows that this supremum is `optimalValue`.

## References

* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory
  and Algorithms*, June 27, 2026 draft, §1.1.1 (histories, history-dependent randomized
  policies, values and the goal (1.1)) and Theorem 1.7 (§1.1.3).
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

namespace HistoryPolicy

section General

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A]
variable {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
  (π : HistoryPolicy available) (s₀ : S)

/-- **Truncated-horizon bound for history-dependent policies.** Let `M` be a stochastic Markov
decision process with finitely many states and finitely many actions, at least one, and let
`γ ≥ 0`. For every history-dependent randomized policy `π`, initial state `s₀`, horizon `N` and
terminal value `W` on states, the discounted expected rewards of the first `N` stages under `π`
from `s₀`, plus `γ ^ N` times the expected value of `W` at the state reached after `N`
transitions, are at most `N` steps of value iteration from `W`, evaluated at `s₀`. -/
theorem sum_range_discountedReward_add_le_valueIteration {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ)
    (W : S → ℝ) :
    ∑ t ∈ Finset.range N, γ ^ t * expectedReward M hM π s₀ t +
        γ ^ N * ∑ x : History S A N, (law M hM π s₀ N x).toReal * W (History.last N x) ≤
      valueIteration M γ N W s₀ := by
  induction N generalizing W with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      one_mul, valueIteration, Function.iterate_zero_apply]
    have h_term : ∀ x : History S A 0,
        (law M hM π s₀ 0 x).toReal * W (History.last 0 x) =
          (if x = s₀ then W x else 0) := by
      intro x
      rw [law_toReal_apply, weight, factors, History.origin,
        History.last, List.prod_nil, mul_one, ite_mul, one_mul,
        zero_mul]
    simp only [h_term, Fintype.sum_ite_eq', le_rfl]
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h_rhs : valueIteration M γ (N + 1) W s₀ =
        valueIteration M γ N (bellman M γ W) s₀ := by
      simp only [valueIteration, Function.iterate_succ_apply]
    rw [h_rhs]
    have h_ih := ih (bellman M γ W)
    rw [add_assoc]
    refine le_trans ?_ h_ih
    apply add_le_add_right
    have h_pow : 0 ≤ γ ^ N := pow_nonneg hγ N
    have h_factor : γ ^ N * expectedReward M hM π s₀ N +
          γ ^ N * γ * ∑ x : History S A (N + 1),
            ((law M hM π s₀ (N + 1)) x).toReal *
              W (History.last (N + 1) x) =
          γ ^ N * (expectedReward M hM π s₀ N + γ *
            ∑ x : History S A (N + 1),
              ((law M hM π s₀ (N + 1)) x).toReal *
                W (History.last (N + 1) x)) := by
      rw [mul_add, ← mul_assoc]
    rw [h_factor]
    refine mul_le_mul_of_nonneg_left ?_ h_pow
    simp only [expectedReward]
    have h_term_eq : (∑ x : History S A (N + 1),
        ((law M hM π s₀ (N + 1)) x).toReal *
          W (History.last (N + 1) x)) =
        ∑ p : History S A N × (A × S),
          ((law M hM π s₀ (N + 1)) p).toReal * W p.2.2 := rfl
    rw [h_term_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    have h_pt : ∀ p : History S A N × (A × S),
        ((law M hM π s₀ (N + 1)) p).toReal *
            M.reward (History.last N p.1) p.2.1 +
            γ * (((law M hM π s₀ (N + 1)) p).toReal * W p.2.2) =
          ((law M hM π s₀ (N + 1)) p).toReal *
            (M.reward (History.last N p.1) p.2.1 + γ * W p.2.2) := by
      intro p
      rw [mul_left_comm γ _ _, ← mul_add]
    simp only [h_pt]
    have h_law := sum_law_succ_mul M hM π s₀ N fun x a s =>
      M.reward (History.last N x) a + γ * W s
    rw [h_law]
    have h_q : ∀ (x : History S A N) (a : A),
        (∑ s, M.prob (History.last N x) a s *
          (M.reward (History.last N x) a + γ * W s)) =
          qValue M γ W (History.last N x) a := by
      intro x a
      have h_pt2 : ∀ s : S, M.prob (History.last N x) a s *
          (M.reward (History.last N x) a + γ * W s) =
          M.prob (History.last N x) a s *
            M.reward (History.last N x) a +
            γ * (M.prob (History.last N x) a s * W s) := by
        intro s
        rw [mul_add, mul_left_comm _ γ _]
      simp only [qValue, h_pt2, Finset.sum_add_distrib,
        ← Finset.sum_mul, hM.2, one_mul, ← Finset.mul_sum]
    simp only [h_q]
    have h_act : ∀ x : History S A N,
        (∑ a, ((π.actionLaw N x) a).toReal *
          qValue M γ W (History.last N x) a) ≤
          bellman M γ W (History.last N x) := by
      intro x
      have h_le : ∀ a : A, ((π.actionLaw N x) a).toReal *
          qValue M γ W (History.last N x) a ≤
          ((π.actionLaw N x) a).toReal *
            bellman M γ W (History.last N x) := by
        intro a
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        exact Finset.le_sup' _ (Finset.mem_univ a)
      have h_mass : (∑ a, ((π.actionLaw N x) a).toReal) = 1 :=
        (isRowStochastic_ofPMF fun _ : Unit => π.actionLaw N x).2 ()
      calc (∑ a, ((π.actionLaw N x) a).toReal *
          qValue M γ W (History.last N x) a)
          ≤ ∑ a, ((π.actionLaw N x) a).toReal *
            bellman M γ W (History.last N x) :=
            Finset.sum_le_sum fun a _ => h_le a
        _ = bellman M γ W (History.last N x) := by
            simp only [← Finset.sum_mul, h_mass, one_mul]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (h_act x) ENNReal.toReal_nonneg

/-- **No history-dependent randomized policy beats the optimal value** (Agarwal, Brantley,
Jiang, Kakade and Sun, Theorem 1.7). Let `M` be a stochastic Markov decision process with
finitely many states and finitely many actions, at least one, and let `0 ≤ γ < 1`. For every
history-dependent randomized policy `π`, whichever sets of available actions restrict it, and
every initial state `s₀`, the discounted value of `π` from `s₀` is at most the optimal value
`optimalValue` at `s₀`, the fixed point of the Bellman optimality operator. -/
theorem discountedValue_le_optimalValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    discountedValue M hM π s₀ γ ≤ optimalValue M γ hM hγ0 hγ1 s₀ := by
  have h_le : ∀ N : ℕ, ∑ t ∈ Finset.range N,
      γ ^ t * expectedReward M hM π s₀ t ≤
      valueIteration M γ N 0 s₀ := by
    intro N
    have h := sum_range_discountedReward_add_le_valueIteration M hM π s₀
      hγ0 N 0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero] at h
    exact h
  have hC : ∀ s a, |M.reward s a| ≤
      ∑ s' : S, ∑ a' : A, |M.reward s' a'| := by
    intro s a
    have h1 : |M.reward s a| ≤ ∑ a' : A, |M.reward s a'| :=
      Finset.single_le_sum
        (fun b _ => abs_nonneg (M.reward s b))
        (Finset.mem_univ a)
    have h2 : (∑ a' : A, |M.reward s a'|) ≤
        ∑ s' : S, ∑ a' : A, |M.reward s' a'| := by
      apply Finset.single_le_sum _ (Finset.mem_univ s)
      intro s' _
      exact Finset.sum_nonneg
        (fun a' _ => abs_nonneg (M.reward s' a'))
    exact le_trans h1 h2
  have hsum : Summable fun t : ℕ =>
      γ ^ t * expectedReward M hM π s₀ t :=
    Summable.of_abs
      (summable_abs_discountedReward M hM π s₀ hγ0 hγ1 hC)
  have h_left : Filter.Tendsto (fun N : ℕ => ∑ t ∈ Finset.range N,
      γ ^ t * expectedReward M hM π s₀ t) Filter.atTop
      (nhds (discountedValue M hM π s₀ γ)) := by
    have h := hsum.tendsto_sum_tsum_nat
    simp only [discountedValue] at h ⊢
    exact h
  have h_right : Filter.Tendsto (fun N : ℕ =>
      valueIteration M γ N 0 s₀) Filter.atTop
      (nhds (optimalValue M γ hM hγ0 hγ1 s₀)) :=
    tendsto_pi_nhds.mp (tendsto_valueIteration hM hγ0 hγ1 0) s₀
  exact le_of_tendsto_of_tendsto' h_left h_right h_le

/-- **Greedy deterministic stationary policies are optimal** (Agarwal, Brantley, Jiang, Kakade
and Sun, Theorem 1.7). Let `M` be a stochastic Markov decision process with finitely many states
and finitely many actions, at least one, let `0 ≤ γ < 1`, and let `V*` be the optimal value. Let
`σ` be a deterministic stationary policy greedy for `V*`: in every state `s`, the action `σ s`
maximizes the action value `r(s, a) + γ ∑ s', P(s, a, s') V*(s')` over all actions `a`. Then
from every initial state `s₀`, the discounted value of the history-dependent policy that plays
`σ` is `V*(s₀)`. -/
theorem discountedValue_ofStationary_eq_optimalValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {σ : S → A} (hσ : ∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s (σ s)) :
    discountedValue M hM (ofStationary σ) s₀ γ = optimalValue M γ hM hγ0 hγ1 s₀ := by
  have hbell : policyBellman M γ σ (optimalValue M γ hM hγ0 hγ1) =
      bellman M γ (optimalValue M γ hM hγ0 hγ1) := by
    funext s
    simp only [policyBellman, bellman]
    apply le_antisymm
    · apply Finset.le_sup'
      exact Finset.mem_univ _
    · apply Finset.sup'_le
      intro a _
      exact hσ s a
  have hfix : policyBellman M γ σ (optimalValue M γ hM hγ0 hγ1) =
      optimalValue M γ hM hγ0 hγ1 := by
    rw [hbell]
    exact bellman_optimalValue hM hγ0 hγ1
  have hval := eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 σ hfix
  rw [discountedValue_ofStationary M hM s₀ hγ0 hγ1 σ]
  exact (congrFun hval s₀).symm

/-- **The greedy policy for the optimal value attains it.** Let `M` be a stochastic Markov
decision process with finitely many states and finitely many actions, at least one, let
`0 ≤ γ < 1`, and let `V*` be the optimal value. From every initial state `s₀`, the discounted
value of the history-dependent policy that plays `greedy M γ V*`, the greedy policy for `V*`, is
`V*(s₀)`. -/
theorem discountedValue_ofStationary_greedy {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    discountedValue M hM (ofStationary (greedy M γ (optimalValue M γ hM hγ0 hγ1))) s₀ γ =
      optimalValue M γ hM hγ0 hγ1 s₀ := by
  rw [discountedValue_ofStationary M hM s₀ hγ0 hγ1]
  exact congrFun (policyValue_greedy hM hγ0 hγ1) s₀

/-- **Deterministic stationary policies suffice.** Let $M$ be a Markov decision process with a
finite set of states $S$, a finite nonempty set of actions $A$, every action available in every
state, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and
sum to $1$ over $s'$, and let $0 \le \gamma < 1$. For a history-dependent randomized policy $\pi$
and a state $s$, let $V^\pi(s) = \sum_{t \ge 0} \gamma^t \, \mathbb{E}^\pi_s[r(s_t, a_t)]$ be its
discounted value from $s$, where $\mathbb{E}^\pi_s$ is the expectation under the law of the
histories of $\pi$ from the initial state $s$. Let $V^*$ be the optimal value, the unique function
with $V^*(s) = \max_{a \in A} \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*(s')\bigr)$ for every
state $s$. Then $V^\pi(s) \le V^*(s)$ for every history-dependent randomized policy $\pi$ and every
state $s$, and some history-dependent randomized policy $\pi$ has $V^\pi(s) = V^*(s)$ for every
state $s$; so for every state $s$ the supremum of $V^\pi(s)$ over these policies is $V^*(s)$, and
one policy attains it for all states at once. Moreover, every deterministic stationary policy
$\sigma : S \to A$ that is greedy for $V^*$, that is, whose action $\sigma(s)$ maximizes
$r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*(s')$ over $a \in A$ in every state $s$, has
$V^\sigma(s) = V^*(s)$ for every state $s$, where $V^\sigma$ is the value of the history-dependent
policy that plays $\sigma$, choosing the action $\sigma(s_t)$ after every history that ends in the
state $s_t$.

In Lean the policies are `HistoryPolicy (fun _ : S => Set.univ)`, with every action available,
and the first claim is that `optimalValue M γ hM hγ0 hγ1` is the greatest element, for the
pointwise order, of the set of value functions `s ↦ discountedValue M hM π s γ`. The value
`discountedValue` is the sum (`tsum`) of the series of discounted expected stage rewards
`expectedReward`, which is absolutely summable here (`summable_abs_discountedReward`). A
deterministic stationary policy `σ : S → A` is greedy for `V*` when
`qValue M γ V* s a ≤ qValue M γ V* s (σ s)` for all `s` and `a`, and the policy that plays it is
`ofStationary σ`. The set of states may be empty.

The source, by Agarwal, Brantley, Jiang, Kakade and Sun, works with a finite or countably infinite
set of states, a finite set of actions, rewards $r(s, a)$ in $[0, 1]$ and $0 \le \gamma < 1$
(Section 1.1, p. 3). Its Theorem 1.7 (Section 1.1.3, p. 6) defines the optimal value $V^\star(s)$
and the optimal action value $Q^\star(s, a)$ as the suprema of $V^\pi(s)$ and of the action value
$Q^\pi(s, a)$, the discounted value of $\pi$ from $s$ when the first action is $a$, over all
policies $\pi$, history-dependent and randomized ones included; these suprema are finite, as every
$V^\pi(s)$ and every $Q^\pi(s, a)$ lies between $0$ and $1/(1 - \gamma)$. The theorem states that a
single deterministic stationary policy $\pi$ has $V^\pi(s) = V^\star(s)$ and
$Q^\pi(s, a) = Q^\star(s, a)$ for every state $s$ and every action $a$. Its proof (p. 7) picks, in
each state $s$, any action $\tilde\pi(s)$ that maximizes over the actions $a$ the expectation of
$r(s, a) + \gamma V^\star(s')$ for a next state $s'$ drawn with probabilities $P(s, a, s')$, and
shows that the deterministic stationary policy $\tilde\pi$ so defined has
$V^{\tilde\pi}(s) = V^\star(s)$ for every state $s$. The statement above identifies the supremum
$V^\star$ with the fixed point of the Bellman optimality operator.

Source: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning:
Theory and Algorithms*, working draft of June 27, 2026, Section 1.1.1 and Theorem 1.7
(Section 1.1.3), pp. 3–7. -/
theorem isGreatest_discountedValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsGreatest (Set.range fun (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s : S) =>
        discountedValue M hM π s γ) (optimalValue M γ hM hγ0 hγ1) ∧
      ∀ σ : S → A, (∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤
          qValue M γ (optimalValue M γ hM hγ0 hγ1) s (σ s)) →
        (fun s => discountedValue M hM (ofStationary σ) s γ) = optimalValue M γ hM hγ0 hγ1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨ofStationary (greedy M γ (optimalValue M γ hM hγ0 hγ1)), ?_⟩
    funext s
    exact discountedValue_ofStationary_greedy M hM s hγ0 hγ1
  · rintro a ⟨π, rfl⟩
    intro s
    exact discountedValue_le_optimalValue M hM π s hγ0 hγ1
  · intro σ hσ
    funext s
    exact discountedValue_ofStationary_eq_optimalValue M hM s hγ0 hγ1 hσ

end General

private theorem ho_cb_stochastic {M : MDP Unit Bool ℝ} (hp : ∀ s a s', M.prob s a s' = 1) :
    M.Stochastic := by
  constructor
  · intro s a s'
    rw [hp s a s']
    norm_num
  · intro s a
    rw [Fintype.sum_unique]
    exact hp s a _

private theorem ho_cb_uniform_apply (a : Bool) : PMF.uniformFintype Bool a = 2⁻¹ := by
  rw [PMF.uniformFintype_apply a, Fintype.card_bool, Nat.cast_ofNat]

private theorem ho_cb_expectedReward {M : MDP Unit Bool ℝ} (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a = if a then 1 else 0)
    {π : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool))}
    (hπ : ∀ t h a, π.actionLaw t h a = 2⁻¹) (t : ℕ) :
    expectedReward M hM π () t = 1 / 2 := by
  have hsum : ∀ (x : History Unit Bool t) (a : Bool),
      ∑ s : Unit, M.prob (History.last t x) a s * M.reward (History.last t x) a =
        M.reward (History.last t x) a := by
    intro x a
    rw [Fintype.sum_unique]
    have h := hM.2 (History.last t x) a
    rw [Fintype.sum_unique] at h
    rw [h, one_mul]
  have hinner : ∀ x : History Unit Bool t,
      (∑ a : Bool, (π.actionLaw t x a).toReal *
        ∑ s : Unit, M.prob (History.last t x) a s * M.reward (History.last t x) a) =
        1 / 2 := by
    intro x
    have e0 : M.reward (History.last t x) false = 0 := by simp [hr]
    have e1 : M.reward (History.last t x) true = 1 := by simp [hr]
    have m0 : (π.actionLaw t x false).toReal = 1 / 2 := by
      rw [hπ]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have m1 : (π.actionLaw t x true).toReal = 1 / 2 := by
      rw [hπ]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    simp only [Fintype.sum_bool, hsum, m0, m1, e0, e1]
    norm_num
  have htot : ∑ x : History Unit Bool t, (law M hM π () t x).toReal = 1 :=
    (isRowStochastic_ofPMF fun _ : Unit => law M hM π () t).2 ()
  unfold expectedReward
  rw [sum_law_succ_mul M hM π () t (fun x a _ => M.reward (History.last t x) a)]
  simp only [hinner]
  rw [← Finset.sum_mul, htot, one_mul]

private theorem ho_cb_discountedValue_coin {M : MDP Unit Bool ℝ} (hM : M.Stochastic)
    {π : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool))}
    (h : ∀ t, expectedReward M hM π () t = 1 / 2) :
    discountedValue M hM π () (1 / 2) = 1 := by
  unfold discountedValue
  simp only [h]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

private theorem ho_cb_value_true {M : MDP Unit Bool ℝ} (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a = if a then 1 else 0) :
    discountedValue M hM (ofStationary fun _ => true) () (1 / 2) = 2 := by
  have hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hfix : policyBellman M (1 / 2) (fun _ => true) (fun _ => 2) = fun _ => 2 := by
    funext s
    simp only [policyBellman, qValue]
    have e1 : M.reward s true = 1 := by simp [hr]
    have hm : ∑ s' : Unit, M.prob s true s' = 1 := hM.2 s true
    rw [Fintype.sum_unique] at hm
    rw [Fintype.sum_unique, hm, e1]
    norm_num
  have hval := eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 (fun _ => true) hfix
  have hcong := congrFun hval ()
  rw [discountedValue_ofStationary M hM () hγ0 hγ1 (fun _ => true)]
  exact hcong.symm

private theorem ho_cb_value_false {M : MDP Unit Bool ℝ} (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a = if a then 1 else 0) :
    discountedValue M hM (ofStationary fun _ => false) () (1 / 2) = 0 := by
  have hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hfix : policyBellman M (1 / 2) (fun _ => false) (fun _ => 0) = fun _ => 0 := by
    funext s
    simp only [policyBellman, qValue]
    have e0 : M.reward s false = 0 := by simp [hr]
    rw [e0]
    simp only [mul_zero, Finset.sum_const_zero]
    norm_num
  have hval := eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 (fun _ => false) hfix
  have hcong := congrFun hval ()
  rw [discountedValue_ofStationary M hM () hγ0 hγ1 (fun _ => false)]
  exact hcong.symm

private theorem ho_cb_optimalValue {M : MDP Unit Bool ℝ} (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a = if a then 1 else 0) (hγ0 : (0 : ℝ) ≤ 1 / 2)
    (hγ1 : (1 / 2 : ℝ) < 1) : optimalValue M (1 / 2) hM hγ0 hγ1 () = 2 := by
  have hfix : bellman M (1 / 2) (fun _ => 2) = fun _ => 2 := by
    funext s
    simp only [bellman]
    apply le_antisymm
    · apply Finset.sup'_le
      intro b _
      cases b
      · simp only [qValue]
        have e0 : M.reward s false = 0 := by simp [hr]
        have hm : ∑ s' : Unit, M.prob s false s' = 1 := hM.2 s false
        rw [Fintype.sum_unique] at hm
        rw [Fintype.sum_unique, hm, e0]
        norm_num
      · simp only [qValue]
        have e1 : M.reward s true = 1 := by simp [hr]
        have hm : ∑ s' : Unit, M.prob s true s' = 1 := hM.2 s true
        rw [Fintype.sum_unique] at hm
        rw [Fintype.sum_unique, hm, e1]
        norm_num
    · have hq : qValue M (1 / 2) (fun _ => 2) s true = 2 := by
        simp only [qValue]
        have e1 : M.reward s true = 1 := by simp [hr]
        have hm : ∑ s' : Unit, M.prob s true s' = 1 := hM.2 s true
        rw [Fintype.sum_unique] at hm
        rw [Fintype.sum_unique, hm, e1]
        norm_num
      have hle : qValue M (1 / 2) (fun _ => 2) s true ≤
          Finset.univ.sup' Finset.univ_nonempty (qValue M (1 / 2) (fun _ => 2) s) :=
        Finset.le_sup' _ (Finset.mem_univ true)
      rw [hq] at hle
      exact hle
  have hval := eq_optimalValue_of_bellman_eq hM hγ0 hγ1 hfix
  have hcong := congrFun hval ()
  exact hcong.symm

/-- **A randomized policy that is not better** (an example, not in the source). There are a
stochastic Markov decision process `M` with one state and two actions, where action `true` pays
`1`, action `false` pays `0` and both return to the state, and a history-dependent randomized
policy `π` that plays each action with probability `1 / 2` after every history, such that, with
discount `1 / 2`, `π` has value `1`, the deterministic stationary policies playing `true` and
`false` have values `2` and `0`, and the optimal value is `2`, larger than the value of `π`.
Randomizing earns the average of the two deterministic values, and the deterministic stationary
policy playing `true` attains the optimal value. -/
theorem exists_randomized_discountedValue_lt_optimalValue :
    ∃ (M : MDP Unit Bool ℝ) (hM : M.Stochastic)
      (π : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool))),
      (∀ s a, M.reward s a = if a then 1 else 0) ∧ (∀ s a s', M.prob s a s' = 1) ∧
      (∀ t h a, π.actionLaw t h a = 2⁻¹) ∧
      discountedValue M hM π () (1 / 2) = 1 ∧
      discountedValue M hM (ofStationary fun _ => true) () (1 / 2) = 2 ∧
      discountedValue M hM (ofStationary fun _ => false) () (1 / 2) = 0 ∧
      ∀ (hγ0 : (0 : ℝ) ≤ 1 / 2) (hγ1 : (1 / 2 : ℝ) < 1),
        optimalValue M (1 / 2) hM hγ0 hγ1 () = 2 ∧
          discountedValue M hM π () (1 / 2) < optimalValue M (1 / 2) hM hγ0 hγ1 () := by
  let MW : MDP Unit Bool ℝ :=
    { reward := fun _ a => if a then 1 else 0, prob := fun _ _ _ => 1 }
  have hMW : MW.Stochastic := ho_cb_stochastic (fun _ _ _ => rfl)
  let πW : HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool)) :=
    { actionLaw := fun _ _ => PMF.uniformFintype Bool,
      available_mass := fun _ _ _ ha => (ha (Set.mem_univ _)).elim }
  have hrW : ∀ s a, MW.reward s a = if a then 1 else 0 := fun _ _ => rfl
  have hpW : ∀ s a s', MW.prob s a s' = 1 := fun _ _ _ => rfl
  have hπW : ∀ t h a, πW.actionLaw t h a = 2⁻¹ := fun _ _ a => ho_cb_uniform_apply a
  have hstage : ∀ t, expectedReward MW hMW πW () t = 1 / 2 :=
    fun t => ho_cb_expectedReward hMW hrW hπW t
  have hcoin : discountedValue MW hMW πW () (1 / 2) = 1 :=
    ho_cb_discountedValue_coin hMW hstage
  have htrue : discountedValue MW hMW (ofStationary fun _ => true) () (1 / 2) = 2 :=
    ho_cb_value_true hMW hrW
  have hfalse : discountedValue MW hMW (ofStationary fun _ => false) () (1 / 2) = 0 :=
    ho_cb_value_false hMW hrW
  refine ⟨MW, hMW, πW, hrW, hpW, hπW, hcoin, htrue, hfalse, ?_⟩
  intro hγ0 hγ1
  refine ⟨ho_cb_optimalValue hMW hrW hγ0 hγ1, ?_⟩
  rw [hcoin, ho_cb_optimalValue hMW hrW hγ0 hγ1]
  norm_num

end HistoryPolicy

end Cslib.Algorithms.Lean.MarkovDecision
