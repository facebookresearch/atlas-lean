/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Absorbing-state Markov decision processes

For a Markov decision process `M`, a discount factor `γ`, a state `s` and a value `u`, the
`s`-absorbing MDP `M.absorbing γ s u` (written `M_{s,u}` below) is `M` with the row of `s`
replaced: every action at `s` earns `(1 - γ) * u` and stays at `s` with probability `1`, and
every other state keeps its rewards and transition probabilities (Agarwal, Kakade and Yang 2020,
Section 4.2). `MDP.Stochastic.absorbing`: it is stochastic when `M` is.

For a stochastic `M` with real rewards and `0 ≤ γ < 1`:

* every deterministic stationary policy has value `u` at `s` in `M_{s,u}`
  (`policyValue_absorbing_self`), and so does the optimal value (`optimalValue_absorbing_self`);
* with `u` the optimal value of `M` at `s`, `M_{s,u}` has the optimal value of `M`
  (`optimalValue_absorbing_optimalValue`); with `u` the value at `s` of a deterministic stationary
  policy `π`, `M_{s,u}` gives `π` its value in `M` (`policyValue_absorbing_policyValue`);
* moving `u` to `u'` moves the value and the action values of every deterministic stationary
  policy by at most `|u - u'|` in every state (`abs_policyValue_absorbing_sub_le`,
  `abs_qValue_policyValue_absorbing_sub_le`), and so for the optimal action values
  (`abs_qValue_optimalValue_absorbing_sub_le`) and the optimal values
  (`abs_optimalValue_absorbing_sub_le`).

`absorbing_state_lemma` states together the policy values at `s`, the two identities of the
second item and the bounds for the optimal and the policy action values, as the source's
Section 4.2 and Lemmas 8 and 9 state them, for deterministic stationary policies. The bound for a
policy comes from the contraction of action values (`abs_qValue_sub_le`): the rewards of `M_{s,u}`
and `M_{s,u'}` differ only at `s`, by `(1 - γ) * |u - u'|`, and their transition probabilities
agree. The optimal bound follows the source's proof of Lemma 9: a policy greedy for the optimal
value of `M_{s,u}` attains it (`policyValue_greedy`) and does no better than the optimal value of
`M_{s,u'}` (`policyValue_le_optimalValue`), so the optimal action values differ by at most as much
as that policy's.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A K : Type*} [DecidableEq S]

/-- **Absorbing-state MDP.** Let $M$ be a Markov decision process with states $S$, actions $A$,
rewards $r(t, a)$ and transition probabilities $P(t, a, t')$ in a ring $K$, let $\gamma \in K$,
let $s$ be a state and let $u \in K$. The $s$-absorbing MDP $M_{s,u}$ has the states and actions
of $M$. In state $s$, every action $a$ has reward $r_{s,u}(s, a) = (1 - \gamma) u$ and transition
probabilities $P_{s,u}(s, a, s) = 1$ and $P_{s,u}(s, a, t') = 0$ for every state $t' \ne s$. In
every state $t \ne s$, the rewards and transition probabilities are those of $M$:
$r_{s,u}(t, a) = r(t, a)$ and $P_{s,u}(t, a, t') = P(t, a, t')$.

Source: A. Agarwal, S. Kakade and L. F. Yang, "Model-Based Reinforcement Learning with a
Generative Model is Minimax Optimal", Proceedings of the Thirty Third Conference on Learning
Theory, PMLR 125 (2020), 67–83, Section 4.2, which defines $M_{s,u}$ for a finite discounted MDP
with rewards in $[0, 1]$ and a real number $u$. -/
def MDP.absorbing [Ring K] (M : MDP S A K) (γ : K) (s : S) (u : K) : MDP S A K where
  reward t a := if t = s then (1 - γ) * u else M.reward t a
  prob t a t' := if t = s then (if t' = s then 1 else 0) else M.prob t a t'

namespace MDP

section Ring

variable [Ring K] {M : MDP S A K} {γ u : K} {s t t' : S} {a : A}

-- The rows of `M.absorbing γ s u`, at `s` and at the other states.

@[simp]
theorem absorbing_reward_self : (M.absorbing γ s u).reward s a = (1 - γ) * u :=
  ite_eq_left rfl

@[simp]
theorem absorbing_prob_self : (M.absorbing γ s u).prob s a t' = if t' = s then 1 else 0 :=
  ite_eq_left rfl

theorem absorbing_reward_of_ne (h : t ≠ s) : (M.absorbing γ s u).reward t a = M.reward t a :=
  ite_eq_right h

theorem absorbing_prob_of_ne (h : t ≠ s) : (M.absorbing γ s u).prob t a t' = M.prob t a t' :=
  ite_eq_right h

end Ring

-- Making a state absorbing keeps an MDP stochastic.
theorem Stochastic.absorbing [Fintype S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : MDP S A K} (hM : M.Stochastic) (γ : K) (s : S) (u : K) :
    (M.absorbing γ s u).Stochastic := by
  refine ⟨fun t a t' => ?_, fun t a => ?_⟩
  · by_cases ht : t = s
    · subst ht
      rw [absorbing_prob_self]
      split_ifs <;> norm_num
    · rw [absorbing_prob_of_ne ht]
      exact hM.1 t a t'
  · by_cases ht : t = s
    · subst ht
      simp only [absorbing_prob_self, Fintype.sum_ite_eq']
    · simp only [absorbing_prob_of_ne ht]
      exact hM.2 t a

end MDP

/-! ## Action values and Bellman updates in the absorbing MDP, in any ordered field -/

section Field

variable [Fintype S] [Field K] {M : MDP S A K} {γ : K} {s t : S}

-- At `s`, every action of `M.absorbing γ s u` has action value `(1 - γ) * u + γ * V s`.
theorem qValue_absorbing_self (u : K) (V : S → K) (a : A) :
    qValue (M.absorbing γ s u) γ V s a = (1 - γ) * u + γ * V s := by
  simp only [qValue, MDP.absorbing_reward_self, MDP.absorbing_prob_self, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq']

-- At every other state, the action values are those of `M`.
theorem qValue_absorbing_of_ne (h : t ≠ s) (u : K) (V : S → K) (a : A) :
    qValue (M.absorbing γ s u) γ V t a = qValue M γ V t a := by
  simp only [qValue, MDP.absorbing_reward_of_ne h, MDP.absorbing_prob_of_ne h]

-- Moving `u` to `u'` changes the action values only at `s`, by `(1 - γ) * (u - u')`.
theorem qValue_absorbing_sub_qValue_absorbing (u u' : K) (V : S → K) (t : S) (a : A) :
    qValue (M.absorbing γ s u) γ V t a - qValue (M.absorbing γ s u') γ V t a =
      if t = s then (1 - γ) * (u - u') else 0 := by
  by_cases h : t = s
  · subst h
    rw [qValue_absorbing_self, qValue_absorbing_self, ite_eq_left rfl]
    ring
  · rw [qValue_absorbing_of_ne h, qValue_absorbing_of_ne h, ite_eq_right h, sub_self]

-- For `γ ≤ 1`, that change is at most `(1 - γ) * |u - u'|`.
theorem abs_qValue_absorbing_sub_qValue_absorbing_le [LinearOrder K] [IsStrictOrderedRing K]
    (hγ1 : γ ≤ 1) (u u' : K) (V : S → K) (t : S) (a : A) :
    |qValue (M.absorbing γ s u) γ V t a - qValue (M.absorbing γ s u') γ V t a| ≤
      (1 - γ) * |u - u'| := by
  rw [qValue_absorbing_sub_qValue_absorbing]
  split_ifs
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hγ1)]
  · rw [abs_zero]
    exact mul_nonneg (sub_nonneg.2 hγ1) (abs_nonneg _)

variable [LinearOrder K] [Fintype A] [Nonempty A]

-- The Bellman optimality update of `M.absorbing γ s u`, at `s` and at the other states.
theorem bellman_absorbing_self (u : K) (V : S → K) :
    bellman (M.absorbing γ s u) γ V s = (1 - γ) * u + γ * V s := by
  simp only [bellman, qValue_absorbing_self]
  exact Finset.sup'_const _ _

theorem bellman_absorbing_of_ne (h : t ≠ s) (u : K) (V : S → K) :
    bellman (M.absorbing γ s u) γ V t = bellman M γ V t := by
  simp only [bellman, qValue_absorbing_of_ne h]

end Field

/-! ## Values of the absorbing MDP -/

section Real

variable [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

-- For `0 ≤ γ < 1` and `0 ≤ c`, two real functions on finitely many states whose differences are
-- all at most `γ * dist V W + (1 - γ) * c` are within `c` of each other in the sup distance.
omit [DecidableEq S] in
private theorem dist_le_of_abs_sub_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V W : S → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, |V t - W t| ≤ γ * dist V W + (1 - γ) * c) : dist V W ≤ c := by
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  have hd : dist V W ≤ γ * dist V W + (1 - γ) * c :=
    (dist_pi_le_iff (add_nonneg (mul_nonneg hγ0 dist_nonneg) (mul_nonneg hγ.le hc))).2
      fun t => (Real.dist_eq (V t) (W t)).trans_le (h t)
  have : (1 - γ) * dist V W ≤ (1 - γ) * c := by linarith
  exact le_of_mul_le_mul_left this hγ

-- Each difference of two real functions on finitely many states is at most their sup distance.
omit [DecidableEq S] in
private theorem abs_sub_le_dist (V W : S → ℝ) (t : S) : |V t - W t| ≤ dist V W :=
  (Real.dist_eq (V t) (W t)).symm.trans_le (dist_le_pi_dist V W t)

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- In `M.absorbing γ s u`, every deterministic stationary policy has value `u` at `s`.
theorem policyValue_absorbing_self (s : S) (u : ℝ) (π : S → A) :
    policyValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 π s = u := by
  have h := congrFun (policyBellman_policyValue (hM.absorbing γ s u) hγ0 hγ1 π) s
  rw [policyBellman, qValue_absorbing_self] at h
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  exact mul_left_cancel₀ hγ.ne' (by linarith)

-- With `u` the value of `π` at `s` in `M`, `M.absorbing γ s u` gives `π` its value in `M`.
theorem policyValue_absorbing_policyValue (s : S) (π : S → A) :
    policyValue (M.absorbing γ s (policyValue M γ hM hγ0 hγ1 π s)) γ (hM.absorbing γ s _) hγ0 hγ1
      π = policyValue M γ hM hγ0 hγ1 π := by
  refine (eq_policyValue_of_policyBellman_eq (hM.absorbing γ s _) hγ0 hγ1 π ?_).symm
  funext t
  by_cases ht : t = s
  · subst ht
    rw [policyBellman, qValue_absorbing_self]
    ring
  · rw [policyBellman, qValue_absorbing_of_ne ht]
    exact congrFun (policyBellman_policyValue hM hγ0 hγ1 π) t

-- Moving `u` to `u'` moves the value of every deterministic stationary policy by at most
-- `|u - u'|` in every state.
theorem abs_policyValue_absorbing_sub_le (s : S) (u u' : ℝ) (π : S → A) (t : S) :
    |policyValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 π t -
      policyValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1 π t| ≤ |u - u'| := by
  set V := policyValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 π
  set W := policyValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1 π
  have hstep (t : S) : |V t - W t| ≤ γ * dist V W + (1 - γ) * |u - u'| := by
    have hV : qValue (M.absorbing γ s u) γ V t (π t) = V t :=
      congrFun (policyBellman_policyValue (hM.absorbing γ s u) hγ0 hγ1 π) t
    have hW : qValue (M.absorbing γ s u') γ W t (π t) = W t :=
      congrFun (policyBellman_policyValue (hM.absorbing γ s u') hγ0 hγ1 π) t
    have h1 := abs_qValue_sub_le (hM.absorbing γ s u) hγ0 (abs_sub_le_dist V W) t (π t)
    have h2 := abs_qValue_absorbing_sub_qValue_absorbing_le (M := M) (s := s) hγ1.le u u' W t (π t)
    rw [hV] at h1
    rw [hW] at h2
    calc |V t - W t| ≤ |V t - qValue (M.absorbing γ s u) γ W t (π t)| +
          |qValue (M.absorbing γ s u) γ W t (π t) - W t| := abs_sub_le _ _ _
      _ ≤ γ * dist V W + (1 - γ) * |u - u'| := add_le_add h1 h2
  exact (abs_sub_le_dist V W t).trans (dist_le_of_abs_sub_le hγ0 hγ1 (abs_nonneg _) hstep)

-- The same bound for the action values of a deterministic stationary policy.
theorem abs_qValue_policyValue_absorbing_sub_le (s : S) (u u' : ℝ) (π : S → A) (t : S) (a : A) :
    |qValue (M.absorbing γ s u) γ (policyValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 π)
        t a -
      qValue (M.absorbing γ s u') γ
        (policyValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1 π) t a| ≤ |u - u'| := by
  set V := policyValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 π
  set W := policyValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1 π
  have h1 := abs_qValue_sub_le (hM.absorbing γ s u) hγ0
    (abs_policyValue_absorbing_sub_le hM hγ0 hγ1 s u u' π) t a
  have h2 := abs_qValue_absorbing_sub_qValue_absorbing_le (M := M) (s := s) hγ1.le u u' W t a
  calc _ ≤ |qValue (M.absorbing γ s u) γ V t a - qValue (M.absorbing γ s u) γ W t a| +
        |qValue (M.absorbing γ s u) γ W t a - qValue (M.absorbing γ s u') γ W t a| :=
        abs_sub_le _ _ _
    _ ≤ γ * |u - u'| + (1 - γ) * |u - u'| := add_le_add h1 h2
    _ = |u - u'| := by ring

variable [Fintype A] [Nonempty A]

-- In `M.absorbing γ s u`, the optimal value at `s` is `u`.
theorem optimalValue_absorbing_self (s : S) (u : ℝ) :
    optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 s = u := by
  have h := congrFun (bellman_optimalValue (hM.absorbing γ s u) hγ0 hγ1) s
  rw [bellman_absorbing_self] at h
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  exact mul_left_cancel₀ hγ.ne' (by linarith)

-- With `u` the optimal value of `M` at `s`, `M.absorbing γ s u` has the optimal value of `M`.
theorem optimalValue_absorbing_optimalValue (s : S) :
    optimalValue (M.absorbing γ s (optimalValue M γ hM hγ0 hγ1 s)) γ (hM.absorbing γ s _) hγ0 hγ1 =
      optimalValue M γ hM hγ0 hγ1 := by
  refine (eq_optimalValue_of_bellman_eq (hM.absorbing γ s _) hγ0 hγ1 ?_).symm
  funext t
  by_cases ht : t = s
  · subst ht
    rw [bellman_absorbing_self]
    ring
  · rw [bellman_absorbing_of_ne ht]
    exact congrFun (bellman_optimalValue hM hγ0 hγ1) t

-- One side of the bound for the optimal action values, by the source's argument: a policy `π`
-- greedy for the optimal value of `M.absorbing γ s u` attains it there, and its value in
-- `M.absorbing γ s u'` is at most the optimal value there.
theorem qValue_optimalValue_absorbing_sub_le (s : S) (u u' : ℝ) (t : S) (a : A) :
    qValue (M.absorbing γ s u) γ (optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1)
        t a -
      qValue (M.absorbing γ s u') γ
        (optimalValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1) t a ≤ |u - u'| := by
  set π := greedy (M.absorbing γ s u) γ
    (optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1)
  have hπ := policyValue_greedy (hM.absorbing γ s u) hγ0 hγ1
  have hle := qValue_mono (hM.absorbing γ s u') hγ0
    (policyValue_le_optimalValue (hM.absorbing γ s u') hγ0 hγ1 π) t a
  have h := abs_qValue_policyValue_absorbing_sub_le hM hγ0 hγ1 s u u' π t a
  rw [hπ] at h
  linarith [(abs_le.1 h).2]

-- Moving `u` to `u'` moves the optimal action values by at most `|u - u'|`.
theorem abs_qValue_optimalValue_absorbing_sub_le (s : S) (u u' : ℝ) (t : S) (a : A) :
    |qValue (M.absorbing γ s u) γ (optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1)
        t a -
      qValue (M.absorbing γ s u') γ
        (optimalValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1) t a| ≤ |u - u'| :=
  abs_sub_le_iff.2 ⟨qValue_optimalValue_absorbing_sub_le hM hγ0 hγ1 s u u' t a,
    (qValue_optimalValue_absorbing_sub_le hM hγ0 hγ1 s u' u t a).trans (abs_sub_comm u' u).le⟩

-- One side of the bound for the optimal values, by the same argument.
theorem optimalValue_absorbing_sub_le (s : S) (u u' : ℝ) (t : S) :
    optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 t -
      optimalValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1 t ≤ |u - u'| := by
  set π := greedy (M.absorbing γ s u) γ
    (optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1)
  have hπ := policyValue_greedy (hM.absorbing γ s u) hγ0 hγ1
  have hle := policyValue_le_optimalValue (hM.absorbing γ s u') hγ0 hγ1 π t
  have h := abs_policyValue_absorbing_sub_le hM hγ0 hγ1 s u u' π t
  rw [hπ] at h
  linarith [(abs_le.1 h).2]

-- Moving `u` to `u'` moves the optimal values by at most `|u - u'|`.
theorem abs_optimalValue_absorbing_sub_le (s : S) (u u' : ℝ) (t : S) :
    |optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 t -
      optimalValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1 t| ≤ |u - u'| :=
  abs_sub_le_iff.2 ⟨optimalValue_absorbing_sub_le hM hγ0 hγ1 s u u' t,
    (optimalValue_absorbing_sub_le hM hγ0 hγ1 s u' u t).trans (abs_sub_comm u' u).le⟩

/-- **Absorbing-state MDP lemma.** Let $M$ be a Markov decision process with finitely many states,
finitely many actions (at least one), real rewards and transition probabilities $P(t, a, t')$
that are nonnegative and sum to $1$ over $t'$, and let $0 \le \gamma < 1$. For a state $s$ and
$u \in \mathbb{R}$, let $M_{s,u}$ be the $s$-absorbing MDP of $M$: every action at $s$ has reward
$(1 - \gamma) u$ and stays at $s$ with probability $1$, and every other state has the rewards and
transition probabilities of $M$. Write $V^\star_M$ for the optimal value of $M$ and $V^\pi_M$ for
the value of a deterministic stationary policy $\pi$ in $M$, and $V^\star_{s,u}$ and
$V^\pi_{s,u}$ for those of $M_{s,u}$. With $r_{s,u}$ and $P_{s,u}$ the rewards and transition
probabilities of $M_{s,u}$, let
$Q^\star_{s,u}(t, a) = r_{s,u}(t, a) + \gamma \sum_{t'} P_{s,u}(t, a, t') V^\star_{s,u}(t')$ be
the Q-value of action $a$ in state $t$ against $V^\star_{s,u}$, and $Q^\pi_{s,u}(t, a)$ the same
with $V^\pi_{s,u}$ in place of $V^\star_{s,u}$. Then, for every state $s$:

1. every deterministic stationary policy $\pi$ has $V^\pi_{s,u}(s) = u$, for every
   $u \in \mathbb{R}$;
2. $V^\star_M = V^\star_{s,u^\star}$ for $u^\star = V^\star_M(s)$, and
   $V^\pi_M = V^\pi_{s,u^\pi}$ for $u^\pi = V^\pi_M(s)$, for every deterministic stationary
   policy $\pi$;
3. for all $u, u' \in \mathbb{R}$ and every deterministic stationary policy $\pi$,
   $\|Q^\star_{s,u} - Q^\star_{s,u'}\|_\infty \le |u - u'|$ and
   $\|Q^\pi_{s,u} - Q^\pi_{s,u'}\|_\infty \le |u - u'|$, where $\|Q - Q'\|_\infty$ is the largest
   value of $|Q(t, a) - Q'(t, a)|$ over states $t$ and actions $a$.

Source: A. Agarwal, S. Kakade and L. F. Yang, "Model-Based Reinforcement Learning with a
Generative Model is Minimax Optimal", Proceedings of the Thirty Third Conference on Learning
Theory, PMLR 125 (2020), 67–83: Section 4.2 for item 1, Lemma 8 for item 2 and Lemma 9 for
item 3, stated there for a finite discounted MDP with rewards in $[0, 1]$ and $0 < \gamma < 1$,
and for all stationary policies, stochastic ones included. -/
theorem absorbing_state_lemma (s : S) :
    (∀ (u : ℝ) (π : S → A),
        policyValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 π s = u) ∧
      (optimalValue M γ hM hγ0 hγ1 =
          optimalValue (M.absorbing γ s (optimalValue M γ hM hγ0 hγ1 s)) γ
            (hM.absorbing γ s _) hγ0 hγ1 ∧
        ∀ π : S → A, policyValue M γ hM hγ0 hγ1 π =
          policyValue (M.absorbing γ s (policyValue M γ hM hγ0 hγ1 π s)) γ
            (hM.absorbing γ s _) hγ0 hγ1 π) ∧
      (∀ u u' : ℝ,
        dist (qValue (M.absorbing γ s u) γ
            (optimalValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1))
          (qValue (M.absorbing γ s u') γ
            (optimalValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1)) ≤ |u - u'|) ∧
      ∀ (u u' : ℝ) (π : S → A),
        dist (qValue (M.absorbing γ s u) γ
            (policyValue (M.absorbing γ s u) γ (hM.absorbing γ s u) hγ0 hγ1 π))
          (qValue (M.absorbing γ s u') γ
            (policyValue (M.absorbing γ s u') γ (hM.absorbing γ s u') hγ0 hγ1 π)) ≤ |u - u'| := by
  refine ⟨policyValue_absorbing_self hM hγ0 hγ1 s,
    ⟨(optimalValue_absorbing_optimalValue hM hγ0 hγ1 s).symm,
      fun π => (policyValue_absorbing_policyValue hM hγ0 hγ1 s π).symm⟩,
    fun u u' => ?_, fun u u' π => ?_⟩
  · refine (dist_pi_le_iff (abs_nonneg _)).2 fun t => (dist_pi_le_iff (abs_nonneg _)).2 fun a => ?_
    rw [Real.dist_eq]
    exact abs_qValue_optimalValue_absorbing_sub_le hM hγ0 hγ1 s u u' t a
  · refine (dist_pi_le_iff (abs_nonneg _)).2 fun t => (dist_pi_le_iff (abs_nonneg _)).2 fun a => ?_
    rw [Real.dist_eq]
    exact abs_qValue_policyValue_absorbing_sub_le hM hγ0 hγ1 s u u' π t a

end Real

end Cslib.Algorithms.Lean.MarkovDecision
