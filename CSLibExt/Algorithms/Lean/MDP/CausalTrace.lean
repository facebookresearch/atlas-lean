/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Data.PNat.Defs

/-!
# Causal traces

The traces of the return-based off-policy operators of Munos, Stepleton, Harutyunyan and
Bellemare (2016): nonnegative coefficients `c_s(a_s, h_s)`, `s ≥ 1`, each a function of the action
at time `s` and of the history up to the state at time `s`; their admissibility for a target and a
behaviour policy; and Markovian traces.

## Main definitions

* `Simplex.CausalTrace X A`: causal traces on states `X` and actions `A`, any types.
* `Simplex.CausalTrace.traceProd`: the product `∏_{s=1}^t c_s` along a trajectory, `1` for `t = 0`.
* `Simplex.CausalTrace.IsAdmissible`, `Simplex.CausalTrace.IsMarkovian`: admissibility for a target
  and a behaviour policy, and Markovian traces.

## Main statements

* `Simplex.CausalTrace.isAdmissible_iff`: where the behaviour probability is positive,
  admissibility is the bound by the ratio of the policies; elsewhere it imposes nothing.
* `HistoryPolicy.law_apply_eq_zero_of_actionLaw_eq_zero`: the law of the histories of a
  history-dependent policy gives mass `0` to every history whose last action has probability `0`
  under the policy.
* `Simplex.CausalTrace.sum_law_mul_traceProd_congr`: for a policy that draws its actions from the
  behaviour policy at the times `s ≥ 1`, the values of a trace at the actions of behaviour
  probability `0` do not change the expectations of its products.

## References

* R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
  Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016),
  arXiv:1606.02647v2, Sections 1, 2, 3.1 and 3.2.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

universe u

/-- **Causal trace.** Let $X$ and $A$ be sets of states and actions, not necessarily finite or
nonempty. For $s \ge 1$ let $H_s$ be the set of histories
$h_s = (x_0, a_0, \dots, x_{s-1}, a_{s-1}, x_s)$ of length $s$, with any states $x_j \in X$ and
actions $a_j \in A$; a history ends with a state and does not contain the action taken there. A
*causal trace* is a sequence $c = (c_s)_{s \ge 1}$ of functions

$$c_s : A \times H_s \to [0, \infty) ;$$

there is no coefficient $c_0$.

In Lean the states and actions are types `X` and `A`, and a history of length `s` is a term of
`History X A s`, the nested pairs `(…((x₀, (a₀, x₁)), (a₁, x₂)) …)`, with last state
`History.last s h`; the histories carry no condition on their actions, so every action is
available in every state. A causal trace `c : CausalTrace X A` has the coefficients
`c.coeff s b h` for `s : ℕ+`, `b : A` and `h : History X A s`, nonnegative by `c.coeff_nonneg`.
The products of a trace along a trajectory are `traceProd`, Markovian traces are `IsMarkovian`,
and admissibility for a target and a behaviour policy is `IsAdmissible`.

The source works with a finite set of states and, for simplicity, a finite set of actions:
"We consider an agent interacting with a Markov Decision Process $(\mathcal X, \mathcal A, \gamma,
P, r)$. $\mathcal X$ is a finite state space, $\mathcal A$ the action space", and "For notational
simplicity we will consider a finite action space, but the case of infinite – possibly continuous –
action space can be handled by the Retrace($\lambda$) algorithm as well." (Section 1, p. 2). It
writes trajectories "$x_0 = x, a_0 = a, r_0, x_1, a_1, r_1, x_2, a_2, r_2, \dots$" and states: "We
denote by $\mathcal F_t$ this sequence up to time $t$" (Section 1, p. 2). It defines its operator
"for some non-negative coefficients $(c_s)$", and "we informally call the coefficients $(c_s)$ the
traces of the operator" (Section 2, p. 3). Its first result holds for "any set of non-negative
coefficients $c_s = c_s(a_s, \mathcal F_s)$ (in order to emphasize that $c_s$ can be a function of
the whole history $\mathcal F_s$)" (Section 3.1, p. 4). The statement above writes the history
$\mathcal F_s$ as $h_s$, which ends with the state $x_s$ and records no rewards, the source's
rewards being "$r_t = r(x_t, a_t)$" (Section 1, p. 2), so that along a trajectory $c_s$ stands for
$c_s(a_s, h_s)$, a function of $(x_0, a_0, \dots, x_s, a_s)$.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016),
arXiv:1606.02647v2, Sections 1, 2 and 3.1 (pp. 2–4). -/
structure CausalTrace (X A : Type u) where
  /-- The coefficient `c_s(b, h)` of the action `b` after the history `h` of length `s ≥ 1`. -/
  coeff : (s : ℕ+) → A → History X A s → ℝ
  /-- The coefficients are nonnegative. -/
  coeff_nonneg : ∀ s b h, 0 ≤ coeff s b h

namespace CausalTrace

variable {X A : Type u}

/-- **Product of a causal trace along a trajectory.** Let $X$ and $A$ be sets of states and
actions, not necessarily finite or nonempty, and let $c$ be a causal trace. For $t \ge 0$, a
history $h_t = (x_0, a_0, \dots, x_t)$ of length $t$ and an action $a_t \in A$, the product of $c$
along the trajectory $(x_0, a_0, \dots, x_t, a_t)$ is

$$\prod_{s=1}^t c_s(a_s, h_s),$$

where $h_s = (x_0, a_0, \dots, x_s)$ is the prefix of $h_t$ of length $s$; it equals $1$ for
$t = 0$, and the initial action $a_0$ carries no coefficient.

In Lean it is `c.traceProd t h a`, with `h : History X A t` and `a = a_t`; `traceProd_zero` and
`traceProd_succ` give its two equations, and `traceProd_nonneg` its sign.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 2 (p. 3): its operator uses the
products of the traces, with "$(\prod_{s=1}^t c_s) = 1$ when $t = 0$". -/
noncomputable def traceProd (c : CausalTrace X A) : (t : ℕ) → History X A t → A → ℝ
  | 0, _, _ => 1
  | t + 1, h, a => traceProd c t h.1 h.2.1 * c.coeff t.succPNat a h

/-- **Markovian causal trace.** Let $X$ and $A$ be sets of states and actions, not necessarily
finite or nonempty. A causal trace $c$ is *Markovian* when there is a function
$f : A \times X \to [0, \infty)$ with $c_s(b, h_s) = f(b, x_s)$ for every $s \ge 1$, every history
$h_s$ of length $s$ with last state $x_s$, and every action $b \in A$: the same function at every
time, of the action and the last state only.

In Lean it is `c.IsMarkovian`, with `f : A → X → ℝ` nonnegative and `History.last s h` the last
state.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 3.2 (p. 5): "We will assume that
$c_s = c_s(a_s, \mathcal F_s) = c(a_s, x_s)$ is Markovian, in the sense that it depends on
$x_s, a_s$ (as well as the policies $\pi$ and $\mu$) only but not on the full past history." -/
def IsMarkovian (c : CausalTrace X A) : Prop :=
  ∃ f : A → X → ℝ, (∀ b x, 0 ≤ f b x) ∧
    ∀ (s : ℕ+) (b : A) (h : History X A s), c.coeff s b h = f b (History.last s h)

/-- **Admissible causal trace.** Let $X$ and $A$ be sets of states and actions, not necessarily
finite or nonempty, let $\pi$ (the target) and $\mu$ (the behaviour) be stochastic policies, which
assign to each state $x$ a finitely supported probability distribution $\pi(\cdot \mid x)$,
$\mu(\cdot \mid x)$ on $A$, and let $c$ be a causal trace. The trace is *admissible* for
$(\pi, \mu)$ when

$$\mu(b \mid x_s)\, c_s(b, h_s) \le \pi(b \mid x_s)$$

for every $s \ge 1$, every history $h_s$ of length $s$ with last state $x_s$, and every action
$b \in A$.

In Lean it is `c.IsAdmissible π μ`, for `π μ : StochasticPolicy X A` with probabilities
`π.prob x b`. Where $\mu(b \mid x_s) > 0$ the condition is the bound
$c_s(b, h_s) \le \pi(b \mid x_s) / \mu(b \mid x_s)$, and where $\mu(b \mid x_s) = 0$ it imposes
nothing (`isAdmissible_iff`).

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 3.1 (p. 4), whose first result
holds "under the assumption that $0 \le c_s \le \frac{\pi(a_s|x_s)}{\mu(a_s|x_s)}$". The product
form above needs no division by $\mu(b \mid x_s)$. -/
def IsAdmissible (c : CausalTrace X A) (π μ : StochasticPolicy X A) : Prop :=
  ∀ (s : ℕ+) (h : History X A s) (b : A),
    μ.prob (History.last s h) b * c.coeff s b h ≤ π.prob (History.last s h) b

theorem traceProd_zero (c : CausalTrace X A) (h : History X A 0) (a : A) :
    c.traceProd 0 h a = 1 :=
  rfl

theorem traceProd_succ (c : CausalTrace X A) (t : ℕ) (h : History X A (t + 1)) (a : A) :
    c.traceProd (t + 1) h a = c.traceProd t h.1 h.2.1 * c.coeff t.succPNat a h :=
  rfl

/- The products of a causal trace are nonnegative. -/
theorem traceProd_nonneg (c : CausalTrace X A) : ∀ (t : ℕ) (h : History X A t) (a : A),
    0 ≤ c.traceProd t h a
  | 0, _, _ => zero_le_one
  | t + 1, h, _ => mul_nonneg (traceProd_nonneg c t h.1 h.2.1) (c.coeff_nonneg _ _ _)

/-- **Admissibility as a bound by the ratio of the policies.** Let $X$ and $A$ be sets of states
and actions, not necessarily finite or nonempty, let $\pi$ and $\mu$ be stochastic policies and let
$c$ be a causal trace. Then $c$ is admissible for $(\pi, \mu)$ if and only if

$$c_s(b, h_s) \le \frac{\pi(b \mid x_s)}{\mu(b \mid x_s)}$$

for every $s \ge 1$, every history $h_s$ of length $s$ with last state $x_s$, and every action $b$
with $\mu(b \mid x_s) > 0$; at the actions with $\mu(b \mid x_s) = 0$ admissibility imposes no
condition on $c_s(b, h_s)$. -/
theorem isAdmissible_iff (c : CausalTrace X A) (π μ : StochasticPolicy X A) :
    c.IsAdmissible π μ ↔ ∀ (s : ℕ+) (h : History X A s) (b : A),
      0 < μ.prob (History.last s h) b →
        c.coeff s b h ≤ π.prob (History.last s h) b / μ.prob (History.last s h) b := by
  constructor
  · intro hc s h b hμ
    rw [le_div_iff₀ hμ, mul_comm]
    exact hc s h b
  · intro hc s h b
    rcases (μ.prob_nonneg (History.last s h) b).eq_or_lt with h0 | hμ
    · rw [← h0, zero_mul]
      exact π.prob_nonneg _ b
    · have := hc s h b hμ
      rw [le_div_iff₀ hμ] at this
      linarith

section BehaviourLaw

variable [Fintype X] [Fintype A] [DecidableEq X] (M : MDP X A ℝ) (hM : M.Stochastic)
  {μ : StochasticPolicy X A} {p : HistoryPolicy (fun _ : X => (Set.univ : Set A))} (x₀ : X)

/- For a finite stochastic Markov decision process `M`, a stochastic policy `μ` and a
history-dependent policy `p` that draws its action from `μ(· | x_s)` at every time `s ≥ 1`, two
causal traces whose coefficients agree wherever the behaviour probability `μ(b | x_s)` is positive
have the same products along every history of length `t + 1` of positive mass. -/
theorem traceProd_eq_of_law_ne_zero
    (hp : ∀ s : ℕ, 1 ≤ s → ∀ (h : History X A s) (b : A),
      (p.actionLaw s h b).toReal = μ.prob (History.last s h) b)
    {c c' : CausalTrace X A}
    (hcc' : ∀ (s : ℕ+) (h : History X A s) (b : A),
      0 < μ.prob (History.last s h) b → c.coeff s b h = c'.coeff s b h) :
    ∀ (t : ℕ) (q : History X A (t + 1)), HistoryPolicy.law M hM p x₀ (t + 1) q ≠ 0 →
      c.traceProd t q.1 q.2.1 = c'.traceProd t q.1 q.2.1
  | 0, _, _ => rfl
  | t + 1, q, hq => by
    obtain ⟨h, a, y⟩ := q
    have hne : (HistoryPolicy.law M hM p x₀ (t + 2) (h, a, y)).toReal ≠ 0 := by
      rw [Ne, ENNReal.toReal_eq_zero_iff, not_or]
      exact ⟨hq, PMF.apply_ne_top _ _⟩
    rw [HistoryPolicy.law_toReal_apply_succ, hp (t + 1) (by omega) h a] at hne
    have hh : HistoryPolicy.law M hM p x₀ (t + 1) h ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hμ : 0 < μ.prob (History.last (t + 1) h) a :=
      (μ.prob_nonneg _ a).lt_of_ne' fun h0 ↦ hne (by rw [h0]; ring)
    change c.traceProd t h.1 h.2.1 * c.coeff t.succPNat a h =
      c'.traceProd t h.1 h.2.1 * c'.coeff t.succPNat a h
    rw [traceProd_eq_of_law_ne_zero hp hcc' t h hh, hcc' t.succPNat h a hμ]

/-- **The values of a trace at actions of behaviour probability zero do not matter.** Let $M$ be
a Markov decision process with finite sets of states $X$ and actions $A$ and transition
probabilities $P$ (nonnegative, summing to $1$ over the next states), every action available in
every state, let $\mu$ be a stochastic policy, and let $p$ be a history-dependent randomized policy
that draws its action from $\mu(\cdot \mid x_s)$ at every time $s \ge 1$, whatever it does at time
$0$. Let $c$ and $c'$ be causal traces with $c_s(b, h_s) = c'_s(b, h_s)$ for every $s \ge 1$, every
history $h_s$ of length $s$ with last state $x_s$, and every action $b$ with
$\mu(b \mid x_s) > 0$. Then, for every initial state $x_0$, every $t \ge 0$ and every real function
$g$ of the histories of length $t + 1$,

$$\mathbb E\Bigl[\Bigl(\prod_{s=1}^t c_s\Bigr) g\Bigr]
  = \mathbb E\Bigl[\Bigl(\prod_{s=1}^t c'_s\Bigr) g\Bigr],$$

the expectations being under the law of the histories of length $t + 1$ of $p$ from $x_0$, with
$\prod_{s=1}^t c_s$ the product of $c$ along the trajectory $(x_0, a_0, \dots, x_t, a_t)$.

In Lean the expectations are the finite sums over `History X A (t + 1)` of the law
`HistoryPolicy.law M hM p x₀ (t + 1)` times `c.traceProd t q.1 q.2.1 * g q`. -/
theorem sum_law_mul_traceProd_congr
    (hp : ∀ s : ℕ, 1 ≤ s → ∀ (h : History X A s) (b : A),
      (p.actionLaw s h b).toReal = μ.prob (History.last s h) b)
    {c c' : CausalTrace X A}
    (hcc' : ∀ (s : ℕ+) (h : History X A s) (b : A),
      0 < μ.prob (History.last s h) b → c.coeff s b h = c'.coeff s b h)
    (t : ℕ) (g : History X A (t + 1) → ℝ) :
    ∑ q : History X A (t + 1),
        (HistoryPolicy.law M hM p x₀ (t + 1) q).toReal * c.traceProd t q.1 q.2.1 * g q =
      ∑ q : History X A (t + 1),
        (HistoryPolicy.law M hM p x₀ (t + 1) q).toReal * c'.traceProd t q.1 q.2.1 * g q := by
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : HistoryPolicy.law M hM p x₀ (t + 1) q = 0
  · simp [hq]
  · rw [traceProd_eq_of_law_ne_zero M hM x₀ hp hcc' t q hq]

end BehaviourLaw

end CausalTrace

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

namespace Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy

universe u

variable {X A : Type u}

/-- **A history-dependent policy never takes an action of probability zero.** Let $M$ be a
Markov decision process with finite sets of states $X$ and actions $A$ and transition
probabilities $P$ (nonnegative, summing to $1$ over the next states), with sets $A(x)$ of available
actions, let $p$ be a history-dependent randomized policy and let $x_0$ be an initial state. For
every $t \ge 0$, every history $h_t$ of length $t$, every action $b$ and every state $y$, if
$p(b \mid h_t) = 0$, then the law of the histories of $p$ from $x_0$ gives mass $0$ to the history
$(h_t, b, y)$ of length $t + 1$.

In Lean the law is `HistoryPolicy.law M hM p x₀`, for the stochastic Markov decision process `M`
(`hM : M.Stochastic`), and the hypothesis is `p.actionLaw t h b = 0`. -/
theorem law_apply_eq_zero_of_actionLaw_eq_zero
    [Fintype X] [Fintype A] [DecidableEq X] {available : X → Set A} (M : MDP X A ℝ)
    (hM : M.Stochastic) (p : HistoryPolicy available) (x₀ : X) {t : ℕ} (h : History X A t)
    (b : A) (y : X) (hb : p.actionLaw t h b = 0) :
    HistoryPolicy.law M hM p x₀ (t + 1) (h, b, y) = 0 := by
  have h0 : (HistoryPolicy.law M hM p x₀ (t + 1) (h, b, y)).toReal = 0 := by
    rw [HistoryPolicy.law_toReal_apply_succ, hb, ENNReal.toReal_zero, mul_zero, zero_mul]
  rcases ENNReal.toReal_eq_zero_iff _ |>.1 h0 with h0 | htop
  · exact h0
  · exact absurd htop (PMF.apply_ne_top _ _)

end Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy
