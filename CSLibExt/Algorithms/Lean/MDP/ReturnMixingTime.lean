/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import CSLibExt.Algorithms.Lean.MDP.EpsilonHorizon
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import MathlibExt.Probability.MarkovChain.CesaroLimit
public import Mathlib.Data.ENat.Lattice

/-!
# The ε-return mixing time of a stationary policy

Fix a Markov decision process `M : MDP S A ℝ` with finitely many states, rewards
`M.reward s a` and transition probabilities `M.prob s a s'`, and a stationary deterministic
policy `π : S → A`.

* `MDP.tStepReturn M π i T` is the `T`-step undiscounted return `U^π_M(i, T)` of `π` from the
  state `i`: the sum, over the paths `p = (i₁, …, i_{T+1})` with `i₁ = i`, of the weight
  `∏_k P(i_k, π(i_k), i_{k+1})` of `p` times the average `(1/T) ∑_k r(i_k, π(i_k))` of the
  rewards along `p`.
* `MDP.IsErgodic M π`: the Markov chain that `π` induces has exactly one stationary
  distribution.
* `MDP.asymptoticReturn M π` is the asymptotic return `U^π_M`: the limit of `U^π_M(i, T)` as
  `T → ∞` when there is exactly one number that is this limit for every start state `i`, and
  `0` otherwise.
* `MDP.returnMixingTime M π ε` is the `ε`-return mixing time, in `ℕ∞`: the least `T ≥ 1` such
  that `|U^π_M(i, T') - U^π_M| ≤ ε` for every `T' ≥ T` and every state `i`, and `⊤` if there is
  none.
* `MDP.mixingPolicies M T ε` is the class `Π^{T,ε}_M` of the ergodic policies whose `ε`-return
  mixing time is at most `T`, and `MDP.optMixingReturn M T ε` is `opt(Π^{T,ε}_M)`, the least
  upper bound of their asymptotic returns (`0` when the class is empty).

## Main results

* `MDP.tendsto_tStepReturn_asymptoticReturn`: for a stochastic `M` and an ergodic `π` with
  stationary distribution `d`, `U^π_M(i, T) → ∑_s d(s) r(s, π(s))` as `T → ∞` from every state
  `i`, and this limit is `U^π_M`.
* `MDP.exists_returnMixingTime_eq`: for a stochastic `M`, an ergodic `π` and `ε > 0`, the
  `ε`-return mixing time is a natural number `T ≥ 1`, it keeps every `U^π_M(i, T')` with
  `T' ≥ T` within `ε` of `U^π_M`, and it is the least such `T`.
* `MDP.exists_asymptoticReturn_eq_optMixingReturn`: with finitely many actions, a nonempty class
  `Π^{T,ε}_M` has a policy whose asymptotic return is `opt(Π^{T,ε}_M)`, and no policy of the
  class has a larger one.

Along the way:

* `MDP.tStepReturn_eq_inv_mul_sum`: for a stochastic `M`, `U^π_M(i, T)` is the average
  `(1/T) ∑_{k < T} (P_π^k r_π)(i)` of the expected rewards of the first `T` steps, where
  `P_π = transitionMatrix M π` and `r_π(s) = r(s, π(s))`;
* `MDP.tStepReturn_eq_truncatedDiscountedValue_div`: for a stochastic `M`, `U^π_M(i, T)` is the
  `T`-step undiscounted return `HistoryPolicy.truncatedDiscountedValue` (with discount `1`) of
  the history-dependent policy `HistoryPolicy.ofStationary π`, divided by `T`;
* `MDP.asymptoticReturn_eq_of_tendsto` and `MDP.asymptoticReturn_eq_zero` unfold the asymptotic
  return, `MDP.returnMixingTime_le_iff` says that the mixing time is at most `T` exactly when
  `T ≥ 1` and `T` itself has the defining property, and `MDP.mixingPolicies_mono` says that
  `Π^{T,ε}_M` grows with `T` and `ε`.

## Implementation notes

Kearns and Singh's Markov decision process (Definition 1) has the states `1, …, N`, the
actions `a₁, …, a_k`, and payoffs attached to states: at each state `i` a payoff distribution
with mean `R_M(i) ∈ [0, R_max]` and variance at most `Var_max`. Here rewards `r(s, a)` depend on
the state and the action; the source's mean payoffs are the case `r(i, a) = R_M(i)` for every
action `a` (the source notes that its results hold for state-action payoffs too). The
definitions use only the means and need no bound on them.

The source calls a policy ergodic when the Markov chain it induces is ergodic, which it explains
as that chain's stationary distribution being well defined (§2). Every finite stochastic chain
has a stationary distribution, so `IsErgodic` reads this as the chain having exactly one. In
the source the asymptotic return is the limit of `U^π_M(i, T)`, which exists and does not
depend on `i` when every policy is ergodic (§2); `tendsto_tStepReturn_asymptoticReturn`
proves both for every ergodic policy of a stochastic MDP, through the Cesàro limit of the powers
of a stochastic matrix with a unique stationary distribution
(`MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow`).

## References

* [M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
  (§§2–3, Definitions 1–6, pp. 211–215)][kearns2002nearoptimal]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology Matrix

namespace MDP

section StationaryPolicies

variable {S A : Type*} [Fintype S]

/-- **T-step undiscounted return of a stationary policy.** Let $M$ be a Markov decision process
with finitely many states $S$, actions $A$, rewards $r(s, a) \in \mathbb{R}$ and real transition
probabilities $P(s, a, s')$, let $\pi : S \to A$ be a stationary deterministic policy, let
$i \in S$ and let $T \in \mathbb{N}$. The $T$-step undiscounted return of $\pi$ from $i$ is

$$
U^\pi_M(i, T) = \sum_{p} \mathrm{Pr}^\pi_M[p] \, U_M(p),
$$

summing over the $T$-paths $p = (i_1, \ldots, i_{T+1})$ of states with $i_1 = i$, where
$\mathrm{Pr}^\pi_M[p] = \prod_{k=1}^{T} P(i_k, \pi(i_k), i_{k+1})$ is the weight of $p$ and
$U_M(p) = \frac{1}{T} \sum_{k=1}^{T} r(i_k, \pi(i_k))$ is the average reward along $p$, read as
$0$ when $T = 0$.

Source: introduced here, for the $T$-step undiscounted return of
[M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(Definitions 3 and 4, pp. 212–213)][kearns2002nearoptimal], which is defined there with the mean
payoff $R_M(i_k) \in [0, R_{\max}]$ of the state $i_k$ in place of $r(i_k, \pi(i_k))$, for
transition probabilities that are nonnegative and sum to $1$ over the next state. -/
noncomputable def tStepReturn (M : MDP S A ℝ) (π : S → A) (i : S) (T : ℕ) : ℝ :=
  ∑ q : Fin T → S,
    (∏ k : Fin T, M.prob ((Fin.cons i q : Fin (T + 1) → S) k.castSucc)
      (π ((Fin.cons i q : Fin (T + 1) → S) k.castSucc)) (q k)) *
    ((∑ k : Fin T, M.reward ((Fin.cons i q : Fin (T + 1) → S) k.castSucc)
      (π ((Fin.cons i q : Fin (T + 1) → S) k.castSucc))) / T)

/-- **Ergodic stationary policy.** Let $M$ be a Markov decision process with finitely many states
$S$, actions $A$ and real transition probabilities $P(s, a, s')$, and let $\pi : S \to A$ be a
stationary deterministic policy. The policy $\pi$ is ergodic when the Markov chain it induces,
which moves from $s$ to $s'$ with probability $P(s, \pi(s), s')$, has exactly one stationary
distribution: there is exactly one $d : S \to \mathbb{R}$ with $d(s) \ge 0$ for every state $s$,
$\sum_{s} d(s) = 1$, and $\sum_{s} d(s) \, P(s, \pi(s), s') = d(s')$ for every state $s'$.

Source: introduced here, making precise the ergodic policies of
[M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(§2, p. 212)][kearns2002nearoptimal], where a policy is ergodic when the Markov chain it induces
is ergodic, explained there as that chain's stationary distribution being well defined. -/
def IsErgodic (M : MDP S A ℝ) (π : S → A) : Prop :=
  ∃! d : S → ℝ, (∀ s, 0 ≤ d s) ∧ ∑ s, d s = 1 ∧ ∀ s', ∑ s, d s * M.prob s (π s) s' = d s'

/-- **Asymptotic undiscounted return of a stationary policy.** Let $M$ be a Markov decision
process with finitely many states $S$, actions $A$, rewards $r(s, a) \in \mathbb{R}$ and real
transition probabilities $P(s, a, s')$, and let $\pi : S \to A$ be a stationary deterministic
policy. For $i \in S$ and $T \in \mathbb{N}$ let $U^\pi_M(i, T)$ be the $T$-step undiscounted
return of $\pi$ from $i$: the sum, over the $T$-paths $p = (i_1, \ldots, i_{T+1})$ of states with
$i_1 = i$, of $\prod_{k=1}^{T} P(i_k, \pi(i_k), i_{k+1})$ times
$\frac{1}{T} \sum_{k=1}^{T} r(i_k, \pi(i_k))$, read as $0$ when $T = 0$. The asymptotic return
$U^\pi_M$ of $\pi$ is the real number $c$ such that $U^\pi_M(i, T) \to c$ as $T \to \infty$ for
every state $i$, when exactly one real number has this property, and $0$ otherwise. In
particular $U^\pi_M = 0$ when $S$ is empty, when some $U^\pi_M(i, T)$ has no limit, and when two
states give different limits.

Source: introduced here, for the asymptotic undiscounted return of
[M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(§2, p. 213)][kearns2002nearoptimal], defined there as the limit of $U^\pi_M(i, T)$ for MDPs in
which every policy is ergodic, where that limit does not depend on $i$. -/
noncomputable def asymptoticReturn (M : MDP S A ℝ) (π : S → A) : ℝ := by
  classical
  exact if h : ∃! c : ℝ, ∀ i, Tendsto (M.tStepReturn π i) atTop (𝓝 c) then h.exists.choose
    else 0

/-- **ε-return mixing time of a stationary policy.** Let $M$ be a Markov decision process with
finitely many states $S$, actions $A$, rewards $r(s, a) \in \mathbb{R}$ and real transition
probabilities $P(s, a, s')$, let $\pi : S \to A$ be a stationary deterministic policy and let
$\varepsilon \in \mathbb{R}$. For $i \in S$ and $T \in \mathbb{N}$ let $U^\pi_M(i, T)$ be the
$T$-step undiscounted return of $\pi$ from $i$: the sum, over the $T$-paths
$p = (i_1, \ldots, i_{T+1})$ of states with $i_1 = i$, of
$\prod_{k=1}^{T} P(i_k, \pi(i_k), i_{k+1})$ times $\frac{1}{T} \sum_{k=1}^{T} r(i_k, \pi(i_k))$,
read as $0$ when $T = 0$. Let $U^\pi_M$ be the asymptotic return of $\pi$: the real number $c$
such that $U^\pi_M(i, T) \to c$ as $T \to \infty$ for every state $i$, when exactly one real
number has this property, and $0$ otherwise. The $\varepsilon$-return mixing time of $\pi$ is
the least natural number $T \ge 1$ such that $|U^\pi_M(i, T') - U^\pi_M| \le \varepsilon$ for
every natural number $T' \ge T$ and every state $i$, and $\infty$ when there is no such $T$.

Source: introduced here, for the $\varepsilon$-return mixing time of
[M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(Definition 5, p. 214)][kearns2002nearoptimal], which is defined there, as the smallest such
$T$, for ergodic policies. -/
noncomputable def returnMixingTime (M : MDP S A ℝ) (π : S → A) (ε : ℝ) : ℕ∞ :=
  ⨅ (T : ℕ) (_ : 1 ≤ T ∧ ∀ T' ≥ T, ∀ i, |M.tStepReturn π i T' - M.asymptoticReturn π| ≤ ε),
    (T : ℕ∞)

/-- **Policies whose ε-return mixing time is at most T.** Let $M$ be a Markov decision process
with finitely many states $S$, actions $A$, rewards $r(s, a) \in \mathbb{R}$ and real transition
probabilities $P(s, a, s')$, let $T \in \mathbb{N}$ and let $\varepsilon \in \mathbb{R}$. For a
stationary deterministic policy $\pi : S \to A$, $i \in S$ and $t \in \mathbb{N}$ let
$U^\pi_M(i, t)$ be the sum, over the $t$-paths $p = (i_1, \ldots, i_{t+1})$ of states with
$i_1 = i$, of $\prod_{k=1}^{t} P(i_k, \pi(i_k), i_{k+1})$ times
$\frac{1}{t} \sum_{k=1}^{t} r(i_k, \pi(i_k))$, read as $0$ when $t = 0$; let the asymptotic
return $U^\pi_M$ be the real number $c$ such that $U^\pi_M(i, t) \to c$ as $t \to \infty$ for
every state $i$, when exactly one real number has this property, and $0$ otherwise; and let the
$\varepsilon$-return mixing time of $\pi$ be the least natural number $t_0 \ge 1$ such that
$|U^\pi_M(i, t) - U^\pi_M| \le \varepsilon$ for every $t \ge t_0$ and every state $i$, and
$\infty$ when there is none. The class $\Pi^{T,\varepsilon}_M$ consists of the stationary
deterministic policies $\pi$ that are ergodic, in that the Markov chain moving from $s$ to $s'$
with probability $P(s, \pi(s), s')$ has exactly one stationary distribution (exactly one
$d : S \to \mathbb{R}$ with $d \ge 0$, $\sum_s d(s) = 1$ and
$\sum_s d(s) \, P(s, \pi(s), s') = d(s')$ for every state $s'$), and whose $\varepsilon$-return
mixing time is at most $T$.

Source: introduced here, for the class $\Pi^{T,\varepsilon}_M$ of
[M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(Definition 6, p. 215)][kearns2002nearoptimal], which is defined there by the ergodic policies
with $\varepsilon$-return mixing time at most $T$. -/
def mixingPolicies (M : MDP S A ℝ) (T : ℕ) (ε : ℝ) : Set (S → A) :=
  {π | M.IsErgodic π ∧ M.returnMixingTime π ε ≤ T}

/-- **Best asymptotic return among the policies that mix within T steps.** Let $M$ be a Markov
decision process with finitely many states $S$, actions $A$, rewards $r(s, a) \in \mathbb{R}$
and real transition probabilities $P(s, a, s')$, let $T \in \mathbb{N}$ and let
$\varepsilon \in \mathbb{R}$. For a stationary deterministic policy $\pi : S \to A$, $i \in S$
and $t \in \mathbb{N}$ let $U^\pi_M(i, t)$ be the sum, over the $t$-paths
$p = (i_1, \ldots, i_{t+1})$ of states with $i_1 = i$, of
$\prod_{k=1}^{t} P(i_k, \pi(i_k), i_{k+1})$ times $\frac{1}{t} \sum_{k=1}^{t} r(i_k, \pi(i_k))$,
read as $0$ when $t = 0$; let the asymptotic return $U^\pi_M$ be the real number $c$ such that
$U^\pi_M(i, t) \to c$ as $t \to \infty$ for every state $i$, when exactly one real number has
this property, and $0$ otherwise; let the $\varepsilon$-return mixing time of $\pi$ be the least
natural number $t_0 \ge 1$ such that $|U^\pi_M(i, t) - U^\pi_M| \le \varepsilon$ for every
$t \ge t_0$ and every state $i$, and $\infty$ when there is none; and let
$\Pi^{T,\varepsilon}_M$ be the class of the policies $\pi$ whose Markov chain, moving from $s$
to $s'$ with probability $P(s, \pi(s), s')$, has exactly one stationary distribution (exactly
one $d : S \to \mathbb{R}$ with $d \ge 0$, $\sum_s d(s) = 1$ and
$\sum_s d(s) \, P(s, \pi(s), s') = d(s')$ for every state $s'$), and whose $\varepsilon$-return
mixing time is at most $T$. Then $\mathrm{opt}(\Pi^{T,\varepsilon}_M)$ is the
least upper bound of the asymptotic returns $U^\pi_M$ of the policies
$\pi \in \Pi^{T,\varepsilon}_M$, read as $0$ when the class is empty or these returns are not
bounded above.

Source: introduced here, for $\mathrm{opt}(\Pi^{T,\varepsilon}_M)$ of
[M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(Definition 6, p. 215)][kearns2002nearoptimal], defined there as the best asymptotic return of
a policy in the class. -/
noncomputable def optMixingReturn (M : MDP S A ℝ) (T : ℕ) (ε : ℝ) : ℝ :=
  sSup (M.asymptoticReturn '' M.mixingPolicies T ε)

/-! ### The `T`-step return as an average of expected rewards -/

variable {M : MDP S A ℝ}

-- The weight `∏_k P(i_k, π(i_k), i_{k+1})` of the path `(i, q 0, …, q (T - 1))`.
private noncomputable def pathWeight (M : MDP S A ℝ) (π : S → A) {T : ℕ} (i : S)
    (q : Fin T → S) : ℝ :=
  ∏ k : Fin T, M.prob ((Fin.cons i q : Fin (T + 1) → S) k.castSucc)
    (π ((Fin.cons i q : Fin (T + 1) → S) k.castSucc)) (q k)

-- The total reward `∑_k r(i_k, π(i_k))` along that path.
private noncomputable def pathReward (M : MDP S A ℝ) (π : S → A) {T : ℕ} (i : S)
    (q : Fin T → S) : ℝ :=
  ∑ k : Fin T, M.reward ((Fin.cons i q : Fin (T + 1) → S) k.castSucc)
    (π ((Fin.cons i q : Fin (T + 1) → S) k.castSucc))

private theorem tStepReturn_eq_sum_path (π : S → A) (i : S) (T : ℕ) :
    M.tStepReturn π i T = ∑ q : Fin T → S, pathWeight M π i q * (pathReward M π i q / T) :=
  rfl

omit [Fintype S] in
private theorem pathWeight_cons (π : S → A) (i j : S) {T : ℕ} (q : Fin T → S) :
    pathWeight M π i (Fin.cons j q : Fin (T + 1) → S) =
      M.prob i (π i) j * pathWeight M π j q := by
  simp [pathWeight, Fin.prod_univ_succ]

omit [Fintype S] in
private theorem pathReward_cons (π : S → A) (i j : S) {T : ℕ} (q : Fin T → S) :
    pathReward M π i (Fin.cons j q : Fin (T + 1) → S) =
      M.reward i (π i) + pathReward M π j q := by
  simp [pathReward, Fin.sum_univ_succ]

-- A sum over the tuples `Fin (T + 1) → S`, split along their first entry.
private theorem sum_fun_fin_succ {T : ℕ} (f : (Fin (T + 1) → S) → ℝ) :
    ∑ q, f q = ∑ j : S, ∑ q : Fin T → S, f (Fin.cons j q) := by
  rw [← (Fin.consEquiv fun _ : Fin (T + 1) => S).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem sum_pathWeight (hM : M.Stochastic) (π : S → A) :
    ∀ (T : ℕ) (i : S), ∑ q : Fin T → S, pathWeight M π i q = 1
  | 0, i => by simp [pathWeight]
  | T + 1, i => by
    rw [sum_fun_fin_succ]
    simp_rw [pathWeight_cons, ← Finset.mul_sum, sum_pathWeight hM π T, mul_one]
    exact hM.2 i (π i)

private theorem sum_pathWeight_mul_pathReward [DecidableEq S] (hM : M.Stochastic) (π : S → A) :
    ∀ (T : ℕ) (i : S), ∑ q : Fin T → S, pathWeight M π i q * pathReward M π i q =
      ∑ k ∈ Finset.range T, (transitionMatrix M π ^ k *ᵥ fun s => M.reward s (π s)) i
  | 0, i => by simp [pathReward]
  | T + 1, i => by
    rw [sum_fun_fin_succ, Finset.sum_range_succ']
    simp_rw [pathWeight_cons, pathReward_cons, pow_succ', ← mulVec_mulVec]
    have hstep : ∀ j : S, ∑ q : Fin T → S,
        M.prob i (π i) j * pathWeight M π j q * (M.reward i (π i) + pathReward M π j q) =
          M.prob i (π i) j * M.reward i (π i) +
            M.prob i (π i) j * ∑ q : Fin T → S, pathWeight M π j q * pathReward M π j q := by
      intro j
      calc ∑ q : Fin T → S,
            M.prob i (π i) j * pathWeight M π j q * (M.reward i (π i) + pathReward M π j q)
          = M.prob i (π i) j * M.reward i (π i) * ∑ q : Fin T → S, pathWeight M π j q +
              M.prob i (π i) j * ∑ q : Fin T → S, pathWeight M π j q * pathReward M π j q := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun q _ => by ring
        _ = _ := by rw [sum_pathWeight hM π T j, mul_one]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2 i (π i), one_mul,
      sum_pathWeight_mul_pathReward hM π T]
    rw [add_comm]
    congr 1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      rfl
    · simp

-- `U^π_M(i, T) = (1/T) ∑_{k < T} (P_π^k r_π)(i)` for a stochastic `M`: the `T`-step return is the
-- average of the expected rewards of the first `T` steps.
theorem tStepReturn_eq_inv_mul_sum [DecidableEq S] (hM : M.Stochastic) (π : S → A) (i : S)
    (T : ℕ) :
    M.tStepReturn π i T = (T : ℝ)⁻¹ *
      ∑ k ∈ Finset.range T, (transitionMatrix M π ^ k *ᵥ fun s => M.reward s (π s)) i := by
  rw [tStepReturn_eq_sum_path, ← sum_pathWeight_mul_pathReward hM π T i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-! ### The asymptotic return of an ergodic policy -/

-- `U^π_M = c` when there is a state and `U^π_M(i, T) → c` as `T → ∞` from every state `i`.
theorem asymptoticReturn_eq_of_tendsto [Nonempty S] {π : S → A} {c : ℝ}
    (h : ∀ i, Tendsto (M.tStepReturn π i) atTop (𝓝 c)) : M.asymptoticReturn π = c := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty S›
  have hex : ∃! c : ℝ, ∀ i, Tendsto (M.tStepReturn π i) atTop (𝓝 c) :=
    ⟨c, h, fun c' hc' => tendsto_nhds_unique (hc' i₀) (h i₀)⟩
  rw [asymptoticReturn, dite_eq_left hex]
  exact tendsto_nhds_unique (hex.exists.choose_spec i₀) (h i₀)

-- `U^π_M = 0` unless exactly one real number is the limit of `U^π_M(i, T)` for every state `i`.
theorem asymptoticReturn_eq_zero {π : S → A}
    (h : ¬ ∃! c : ℝ, ∀ i, Tendsto (M.tStepReturn π i) atTop (𝓝 c)) :
    M.asymptoticReturn π = 0 := by
  classical
  rw [asymptoticReturn, dite_eq_right h]

/-- **The asymptotic return of an ergodic policy is its stationary mean reward.** Let $M$ be a
Markov decision process with finitely many states $S$, actions $A$, rewards
$r(s, a) \in \mathbb{R}$ and transition probabilities $P(s, a, s') \ge 0$ with
$\sum_{s'} P(s, a, s') = 1$, let $\pi : S \to A$ be an ergodic stationary deterministic policy,
one whose Markov chain, moving from $s$ to $s'$ with probability $P(s, \pi(s), s')$, has exactly
one stationary distribution, and let $d$ be that stationary distribution: $d(s) \ge 0$,
$\sum_s d(s) = 1$ and $\sum_s d(s) \, P(s, \pi(s), s') = d(s')$ for every state $s'$. For
$i \in S$ and $T \in \mathbb{N}$ let $U^\pi_M(i, T)$ be the $T$-step undiscounted return of
$\pi$ from $i$: the sum, over the $T$-paths $p = (i_1, \ldots, i_{T+1})$ of states with
$i_1 = i$, of $\prod_{k=1}^{T} P(i_k, \pi(i_k), i_{k+1})$ times
$\frac{1}{T} \sum_{k=1}^{T} r(i_k, \pi(i_k))$, read as $0$ when $T = 0$. Then for every state
$i$,

$$
U^\pi_M(i, T) \to \sum_{s \in S} d(s) \, r(s, \pi(s)) \qquad (T \to \infty),
$$

so this limit does not depend on $i$, and it is the asymptotic return $U^\pi_M$ of $\pi$, defined
as the real number $c$ such that $U^\pi_M(i, T) \to c$ for every state $i$ when exactly one real
number has this property, and $0$ otherwise.

Source: [M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(§2, p. 213)][kearns2002nearoptimal], for the existence of the limit and its independence of the
start state, which are stated there without proof for MDPs in which every policy is ergodic; the
value of the limit is derived here. -/
theorem tendsto_tStepReturn_asymptoticReturn (hM : M.Stochastic) {π : S → A}
    (hπ : M.IsErgodic π) {d : S → ℝ}
    (hd : (∀ s, 0 ≤ d s) ∧ ∑ s, d s = 1 ∧ ∀ s', ∑ s, d s * M.prob s (π s) s' = d s') :
    (∀ i, Tendsto (M.tStepReturn π i) atTop (𝓝 (∑ s, d s * M.reward s (π s)))) ∧
      M.asymptoticReturn π = ∑ s, d s * M.reward s (π s) := by
  classical
  set r : S → ℝ := fun s => M.reward s (π s) with hr
  have hP := transitionMatrix_mem_rowStochastic hM π
  have huniq : ∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      w ᵥ* transitionMatrix M π = w → w = d := by
    intro w hw0 hw1 hwP
    refine hπ.unique ⟨hw0, hw1, fun s' => ?_⟩ hd
    have := congrFun hwP s'
    simpa [vecMul, dotProduct, transitionMatrix] using this
  have hlim : ∀ i, Tendsto (M.tStepReturn π i) atTop (𝓝 (∑ s, d s * M.reward s (π s))) := by
    intro i
    have h := MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow
      hP huniq (v₀ := Pi.single i 1) (by simp) r
    have hval : r ⬝ᵥ d = ∑ s, d s * M.reward s (π s) := by
      simp [hr, dotProduct, mul_comm]
    rw [hval] at h
    refine h.congr fun T => ?_
    rw [tStepReturn_eq_inv_mul_sum hM π i T]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [single_one_vecMul, dotProduct_comm]
    rfl
  have hne : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    simp at hd
  exact ⟨hlim, asymptoticReturn_eq_of_tendsto hlim⟩

/-! ### The ε-return mixing time -/

-- The `ε`-return mixing time is at most `T` exactly when `T ≥ 1` and every horizon `T' ≥ T` keeps
-- every `U^π_M(i, T')` within `ε` of `U^π_M`.
theorem returnMixingTime_le_iff {π : S → A} {ε : ℝ} {T : ℕ} :
    M.returnMixingTime π ε ≤ T ↔
      1 ≤ T ∧ ∀ T' ≥ T, ∀ i, |M.tStepReturn π i T' - M.asymptoticReturn π| ≤ ε := by
  constructor
  · intro h
    have hlt : M.returnMixingTime π ε < ((T + 1 : ℕ) : ℕ∞) :=
      h.trans_lt (by exact_mod_cast Nat.lt_succ_self T)
    obtain ⟨T₀, h₀⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hT₀, h₁⟩ := iInf_lt_iff.1 h₀
    have hle : T₀ ≤ T := Nat.lt_succ_iff.1 (by exact_mod_cast h₁)
    exact ⟨hT₀.1.trans hle, fun T' hT' i => hT₀.2 T' (hle.trans hT') i⟩
  · intro h
    exact iInf₂_le T h

/-- **The ε-return mixing time of an ergodic policy exists.** Let $M$ be a Markov decision
process with finitely many states $S$, actions $A$, rewards $r(s, a) \in \mathbb{R}$ and
transition probabilities $P(s, a, s') \ge 0$ with $\sum_{s'} P(s, a, s') = 1$, let
$\pi : S \to A$ be an ergodic stationary deterministic policy, one whose Markov chain, moving
from $s$ to $s'$ with probability $P(s, \pi(s), s')$, has exactly one stationary distribution
(exactly one $d : S \to \mathbb{R}$ with $d \ge 0$, $\sum_s d(s) = 1$ and
$\sum_s d(s) \, P(s, \pi(s), s') = d(s')$ for every state $s'$), and let $\varepsilon > 0$. For
$i \in S$ and $T \in \mathbb{N}$ let $U^\pi_M(i, T)$ be the sum, over the $T$-paths
$p = (i_1, \ldots, i_{T+1})$ of states with $i_1 = i$, of
$\prod_{k=1}^{T} P(i_k, \pi(i_k), i_{k+1})$ times $\frac{1}{T} \sum_{k=1}^{T} r(i_k, \pi(i_k))$,
read as $0$ when $T = 0$, and let the asymptotic return $U^\pi_M$ be the real number $c$ such
that $U^\pi_M(i, T) \to c$ as $T \to \infty$ for every state $i$, when exactly one real number
has this property, and $0$ otherwise. Then some natural number $T \ge 1$ has
$|U^\pi_M(i, T') - U^\pi_M| \le \varepsilon$ for every $T' \ge T$ and every state $i$, so the
$\varepsilon$-return mixing time of $\pi$, the least such $T$ (and $\infty$ when there is none),
is a natural number $T \ge 1$ with this property, and no natural number $T_0 \ge 1$ with this
property is smaller.

Source: derived here, for the $\varepsilon$-return mixing time of
[M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(Definition 5, p. 214)][kearns2002nearoptimal], which is defined there as this smallest $T$. -/
theorem exists_returnMixingTime_eq (hM : M.Stochastic) {π : S → A} (hπ : M.IsErgodic π)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, M.returnMixingTime π ε = T ∧ 1 ≤ T ∧
      (∀ T' ≥ T, ∀ i, |M.tStepReturn π i T' - M.asymptoticReturn π| ≤ ε) ∧
      ∀ T₀ : ℕ, 1 ≤ T₀ →
        (∀ T' ≥ T₀, ∀ i, |M.tStepReturn π i T' - M.asymptoticReturn π| ≤ ε) → T ≤ T₀ := by
  obtain ⟨d, hd, -⟩ := id hπ
  have hlim := tendsto_tStepReturn_asymptoticReturn hM hπ hd
  have hconv : ∀ i, Tendsto (M.tStepReturn π i) atTop (𝓝 (M.asymptoticReturn π)) := by
    rw [hlim.2]
    exact hlim.1
  have hev : ∀ᶠ T' in atTop, ∀ i, |M.tStepReturn π i T' - M.asymptoticReturn π| ≤ ε := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(hconv i).eventually (Metric.closedBall_mem_nhds _ hε)] with T' hT'
    simpa [Metric.mem_closedBall, Real.dist_eq] using hT'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have hle : M.returnMixingTime π ε ≤ (max N 1 : ℕ) :=
    returnMixingTime_le_iff.2
      ⟨le_max_right _ _, fun T' hT' i => hN T' ((le_max_left _ _).trans hT') i⟩
  obtain ⟨T, hT⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  obtain ⟨hT1, hTprop⟩ := returnMixingTime_le_iff.1 hT.ge
  refine ⟨T, hT.symm, hT1, hTprop, fun T₀ hT₀ hprop => ?_⟩
  have h₀ : M.returnMixingTime π ε ≤ T₀ := returnMixingTime_le_iff.2 ⟨hT₀, hprop⟩
  rw [← hT] at h₀
  exact_mod_cast h₀

/-! ### The best asymptotic return in a class -/

/-- **The best asymptotic return among the policies that mix within T steps is attained.** Let
$M$ be a Markov decision process with finitely many states $S$, finitely many actions $A$,
rewards $r(s, a) \in \mathbb{R}$ and real transition probabilities $P(s, a, s')$, let
$T \in \mathbb{N}$ and let $\varepsilon \in \mathbb{R}$. For a stationary deterministic policy
$\pi : S \to A$, $i \in S$ and $t \in \mathbb{N}$ let $U^\pi_M(i, t)$ be the sum, over the
$t$-paths $p = (i_1, \ldots, i_{t+1})$ of states with $i_1 = i$, of
$\prod_{k=1}^{t} P(i_k, \pi(i_k), i_{k+1})$ times $\frac{1}{t} \sum_{k=1}^{t} r(i_k, \pi(i_k))$,
read as $0$ when $t = 0$; let the asymptotic return $U^\pi_M$ be the real number $c$ such that
$U^\pi_M(i, t) \to c$ as $t \to \infty$ for every state $i$, when exactly one real number has
this property, and $0$ otherwise; let the $\varepsilon$-return mixing time of $\pi$ be the least
natural number $t_0 \ge 1$ such that $|U^\pi_M(i, t) - U^\pi_M| \le \varepsilon$ for every
$t \ge t_0$ and every state $i$, and $\infty$ when there is none; let
$\Pi^{T,\varepsilon}_M$ be the class of the policies $\pi$ whose Markov chain, moving from $s$
to $s'$ with probability $P(s, \pi(s), s')$, has exactly one stationary distribution (exactly
one $d : S \to \mathbb{R}$ with $d \ge 0$, $\sum_s d(s) = 1$ and
$\sum_s d(s) \, P(s, \pi(s), s') = d(s')$ for every state $s'$), and whose $\varepsilon$-return
mixing time is at most $T$; and let $\mathrm{opt}(\Pi^{T,\varepsilon}_M)$
be the least upper bound of the asymptotic returns of the policies in $\Pi^{T,\varepsilon}_M$,
read as $0$ when the class is empty or these returns are not bounded above. If
$\Pi^{T,\varepsilon}_M$ is nonempty, then some $\pi \in \Pi^{T,\varepsilon}_M$ has
$U^\pi_M = \mathrm{opt}(\Pi^{T,\varepsilon}_M)$, and every $\pi \in \Pi^{T,\varepsilon}_M$ has
$U^\pi_M \le \mathrm{opt}(\Pi^{T,\varepsilon}_M)$.

Source: derived here, for $\mathrm{opt}(\Pi^{T,\varepsilon}_M)$ of
[M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(Definition 6, p. 215)][kearns2002nearoptimal], which is defined there as the best asymptotic
return of a policy in the class. -/
theorem exists_asymptoticReturn_eq_optMixingReturn [Finite A] {T : ℕ} {ε : ℝ}
    (h : (M.mixingPolicies T ε).Nonempty) :
    (∃ π ∈ M.mixingPolicies T ε, M.asymptoticReturn π = M.optMixingReturn T ε) ∧
      ∀ π ∈ M.mixingPolicies T ε, M.asymptoticReturn π ≤ M.optMixingReturn T ε := by
  have hfin : (M.asymptoticReturn '' M.mixingPolicies T ε).Finite := (Set.toFinite _).image _
  refine ⟨?_, fun π hπ => le_csSup hfin.bddAbove (Set.mem_image_of_mem _ hπ)⟩
  obtain ⟨π, hπ, hπeq⟩ := (h.image _).csSup_mem hfin
  exact ⟨π, hπ, hπeq⟩

-- The class `Π^{T,ε}_M` grows with `T` and with `ε`.
theorem mixingPolicies_mono {T₁ T₂ : ℕ} {ε₁ ε₂ : ℝ} (hT : T₁ ≤ T₂) (hε : ε₁ ≤ ε₂) :
    M.mixingPolicies T₁ ε₁ ⊆ M.mixingPolicies T₂ ε₂ := by
  rintro π ⟨hπ, hmix⟩
  refine ⟨hπ, ?_⟩
  rw [returnMixingTime_le_iff] at hmix ⊢
  exact ⟨hmix.1.trans hT, fun T' hT' i => (hmix.2 T' (hT.trans hT') i).trans hε⟩

end StationaryPolicies

/-! ### The `T`-step return of the history-dependent policy that plays `π` -/

section HistoryPolicy

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {M : MDP S A ℝ}

open HistoryPolicy

-- Under the trajectory law of the policy that plays `σ` from `s`, the expected value of `f` at
-- the last state of a history of `t` transitions is `(P_σ^t f)(s)`.
private theorem sum_law_ofStationary_mul (hM : M.Stochastic) (σ : S → A) :
    ∀ (t : ℕ) (f : S → ℝ) (s : S),
      ∑ x : History S A t, (law M hM (ofStationary σ) s t x).toReal * f (History.last t x) =
        (transitionMatrix M σ ^ t *ᵥ f) s
  | 0, f, s => by
    rw [pow_zero, one_mulVec, Finset.sum_congr rfl fun x _ => by rw [law_toReal_apply]]
    change ∑ x : S, ((if x = s then 1 else 0) * List.prod ([] : List ℝ)) * f x = f s
    simp
  | t + 1, f, s => by
    change ∑ p : History S A t × (A × S),
      (law M hM (ofStationary σ) s (t + 1) p).toReal * f p.2.2 = _
    rw [sum_law_succ_mul M hM (ofStationary σ) s t (fun _ _ s' => f s')]
    have hpure : ∀ x : History S A t,
        ∑ a, ((ofStationary σ).actionLaw t x a).toReal *
            ∑ s', M.prob (History.last t x) a s' * f s' =
          (transitionMatrix M σ *ᵥ f) (History.last t x) := by
      intro x
      rw [ofStationary_actionLaw, Finset.sum_eq_single (σ (History.last t x))]
      · simp [mulVec, dotProduct, transitionMatrix]
      · intro a _ ha
        simp [PMF.pure_apply_of_ne _ _ ha]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hpure]
    rw [sum_law_ofStationary_mul hM σ t (transitionMatrix M σ *ᵥ f) s, mulVec_mulVec, ← pow_succ]

-- The expected reward at step `t` of the policy that plays `σ` from `s` is `(P_σ^t r_σ)(s)`.
private theorem expectedReward_ofStationary (hM : M.Stochastic) (σ : S → A) (s : S) (t : ℕ) :
    expectedReward M hM (ofStationary σ) s t =
      (transitionMatrix M σ ^ t *ᵥ fun s' => M.reward s' (σ s')) s := by
  rw [← sum_law_ofStationary_mul hM σ t, expectedReward,
    sum_law_succ_mul M hM (ofStationary σ) s t (fun x a _ => M.reward (History.last t x) a)]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [ofStationary_actionLaw, Finset.sum_eq_single (σ (History.last t x))]
  · simp [← Finset.sum_mul, hM.2]
  · intro a _ ha
    simp [PMF.pure_apply_of_ne _ _ ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

-- For a stochastic `M`, `U^π_M(i, T)` is the `T`-step undiscounted return of the
-- history-dependent policy that plays `π` at the current state, divided by `T`.
theorem tStepReturn_eq_truncatedDiscountedValue_div (hM : M.Stochastic) (π : S → A) (i : S)
    (T : ℕ) :
    M.tStepReturn π i T = truncatedDiscountedValue M hM (ofStationary π) i 1 T / T := by
  rw [tStepReturn_eq_inv_mul_sum hM, truncatedDiscountedValue_eq_sum]
  simp only [one_pow, one_mul, expectedReward_ofStationary hM]
  rw [div_eq_inv_mul]

end HistoryPolicy

end MDP

end Cslib.Algorithms.Lean.MarkovDecision
