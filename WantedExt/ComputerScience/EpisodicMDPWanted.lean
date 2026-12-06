/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Episodic Markov decision processes with stage-dependent transitions

A tabular episodic MDP with horizon `H` has finite state and action sets and, for each
stage, its own transition kernel and reward function with values in `[0, 1]`; an episode
runs the `H` stages once. It is stationary, or time-homogeneous, when the transitions
and rewards do not depend on the stage.

The model `MDP(S, A, H, P, r)` is a family `stages : Fin H → MDP S A ℝ` of Markov
decision processes (`Cslib.Algorithms.Lean.MarkovDecision.MDP`), one per stage: stage `h`
has reward `r_h(x, a) = (stages h).reward x a` and transition probabilities
`P_h(y ∣ x, a) = (stages h).prob x a y`, stochastic in the sense of `MDP.Stochastic`.
Stages are numbered from `0`: stage `h : Fin H` is stage `h + 1` of the numbering
`1, …, H`, and `Fin.last H` is the terminal stage `H + 1` with value `0`.

A deterministic Markov policy is `π : Fin H → S → A`. Its value `V_h^π(x)` at stage
`h : Fin (H + 1)` in state `x` (`policyValue`) is the expected sum of rewards along the
trajectory that `π` generates: the sum over all continuations
`τ = (x_{h+1}, …, x_H) ∈ S^{H-h}` of the trajectory probability (`trajProb`, the
product of the `P_{h'}` transition probabilities along `τ` under `π`) times the sum of
the rewards collected along `τ` (`trajReward`). The action value `Q_h^π(x, a)`
(`policyActionValue`) is the same trajectory expectation with the action at stage `h`
fixed to `a`, formalized as the value of the policy that plays `a` at stage `h` in
state `x` and follows `π` elsewhere. The optimal value `V_h^⋆` (`optimalValue`) is the
supremum of `V_h^π` over the deterministic Markov policies, and the optimal action
value `Q_h^⋆` (`optimalActionValue`) the supremum of `Q_h^π` over the policies; the
policy set is finite, so the suprema below are `Finset.sup'` over all policies.

Main result (`bellman_optimality`): the Bellman equations for every policy with the
bounds `0 ≤ V_h^π ≤ H - h`, the Bellman optimality recursion
`Q_h^⋆ = r_h + P_h V_{h+1}^⋆` with `V_h^⋆(x) = max_a Q_h^⋆(x, a)`, no policy beating
the optimal value, and every stage-wise greedy policy for `Q^⋆` attaining it at every
stage and state simultaneously.

## References

* C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
  Efficient?*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018),
  Section 2 (the model, the Bellman equations (2.1)) and footnote 2 (stationary
  versus stage-dependent transitions).
* M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement
  Learning*, Proceedings of the 34th International Conference on Machine Learning
  (ICML 2017), PMLR 70, Section 2 and Assumption 1 (one transition distribution `P`
  for all stages, deterministic rewards in `[0, 1]`); arXiv:1703.05449v2.
* O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic Reinforcement
  Learning in Finite MDPs: Minimax Lower Bounds Revisited*, Proceedings of the 32nd
  International Conference on Algorithmic Learning Theory (ALT 2021), PMLR 132,
  Section 2 (Markov and history-dependent policies, sufficiency of Markov policies).
* Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, *Settling the Sample Complexity of
  Online Reinforcement Learning*, arXiv:2307.13586v4, Section 2 and Assumption 1
  (total reward of an episode in `[0, H]`).
* Y. Li, R. Wang and L. F. Yang, *Settling the Horizon-Dependence of Sample
  Complexity in Reinforcement Learning*, 2021 IEEE 62nd Annual Symposium on
  Foundations of Computer Science (FOCS 2021), Section II and Assumption II.1
  (time-invariant transitions, total reward at most 1), doi:10.1109/FOCS52979.2021.00097.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.EpisodicMDP

/-- **Trajectory probability.** Let `stages : Fin H → MDP S A ℝ` be the stage Markov
decision processes of a tabular episodic MDP with finite states and actions, let
`π : Fin H → S → A` be a deterministic Markov policy, and fix a stage
`h : Fin (H + 1)` and a state `x`. For a continuation `τ : Fin (H - h) → S` of the
future states `(x_{h+1}, …, x_H)`, the trajectory probability is the product over the
`H - h` remaining stages of the transition probabilities along `τ` under `π`. -/
public noncomputable def trajProb {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (stages : Fin H → MDP S A ℝ) (π : Fin H → S → A)
    (h : Fin (H + 1)) (x : S) (τ : Fin (H - h.val) → S) : ℝ :=
  ∏ j : Fin (H - h.val),
    let hj : Fin H := ⟨h.val + j.val, by have hj2 := j.2; have hh2 := h.2; omega⟩
    (stages hj).prob (Fin.cases x τ j.castSucc) (π hj (Fin.cases x τ j.castSucc))
      (Fin.cases x τ j.succ)

/-- **Trajectory return.** Let `stages : Fin H → MDP S A ℝ` be the stage Markov
decision processes of a tabular episodic MDP with finite states and actions, let
`π : Fin H → S → A` be a deterministic Markov policy, and fix a stage
`h : Fin (H + 1)` and a state `x`. For a continuation `τ : Fin (H - h) → S` of the
future states `(x_{h+1}, …, x_H)`, the trajectory return is the sum of the rewards
collected along `τ` under `π` from stage `h` on. -/
public noncomputable def trajReward {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (stages : Fin H → MDP S A ℝ) (π : Fin H → S → A)
    (h : Fin (H + 1)) (x : S) (τ : Fin (H - h.val) → S) : ℝ :=
  ∑ j : Fin (H - h.val),
    let hj : Fin H := ⟨h.val + j.val, by have hj2 := j.2; have hh2 := h.2; omega⟩
    (stages hj).reward (Fin.cases x τ j.castSucc) (π hj (Fin.cases x τ j.castSucc))

/-- **Value of a Markov policy.** Let `stages : Fin H → MDP S A ℝ` be the stage Markov
decision processes of a tabular episodic MDP with finite states and actions, and let
`π : Fin H → S → A` be a deterministic Markov policy. The value `V_h^π(x)` at stage
`h : Fin (H + 1)` in state `x` is the expected sum of the rewards from stage `h` on
under the states that `π` generates: the sum over all continuations
`τ = (x_{h+1}, …, x_H)` of the trajectory probability times the trajectory return.
At the terminal stage `H` the sum of rewards is empty, so the value is `0`. -/
public noncomputable def policyValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (stages : Fin H → MDP S A ℝ) (π : Fin H → S → A)
    (h : Fin (H + 1)) (x : S) : ℝ :=
  ∑ τ : Fin (H - h.val) → S, trajProb stages π h x τ * trajReward stages π h x τ

/-- **Action value of a Markov policy.** Let `stages : Fin H → MDP S A ℝ` be the stage
Markov decision processes of a tabular episodic MDP with finite states and actions,
and let `π : Fin H → S → A` be a deterministic Markov policy. The action value
`Q_h^π(x, a)` is the expected sum of the rewards from stage `h` on when the first
action is fixed to `a`: the value of the policy that plays `a` at stage `h` in state
`x` and follows `π` at every other stage and state. -/
public noncomputable def policyActionValue {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {H : ℕ} (stages : Fin H → MDP S A ℝ) (π : Fin H → S → A)
    (h : Fin H) (x : S) (a : A) : ℝ :=
  haveI := Classical.propDecidable
  policyValue stages (fun h' s => if h' = h ∧ s = x then a else π h' s) h.castSucc x

/-- **Optimal value.** Let `stages : Fin H → MDP S A ℝ` be the stage Markov decision
processes of a tabular episodic MDP with finite states and actions. The optimal value
`V_h^⋆(x) = sup_π V_h^π(x)` at stage `h : Fin (H + 1)` in state `x` is the supremum
over the deterministic Markov policies of the policy value; the policy set is finite,
so this is the maximum. -/
public noncomputable def optimalValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (stages : Fin H → MDP S A ℝ) (h : Fin (H + 1)) (x : S) : ℝ :=
  haveI := Fintype.ofFinite (Fin H → S → A)
  Finset.univ.sup' Finset.univ_nonempty (fun π => policyValue stages π h x)

/-- **Optimal action value.** Let `stages : Fin H → MDP S A ℝ` be the stage Markov
decision processes of a tabular episodic MDP with finite states and actions. The
optimal action value `Q_h^⋆(x, a) = sup_π Q_h^π(x, a)` is the supremum over the
deterministic Markov policies of the action value; the policy set is finite, so this
is the maximum. -/
public noncomputable def optimalActionValue {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {H : ℕ} (stages : Fin H → MDP S A ℝ) (h : Fin H) (x : S) (a : A) : ℝ :=
  haveI := Fintype.ofFinite (Fin H → S → A)
  Finset.univ.sup' Finset.univ_nonempty (fun π => policyActionValue stages π h x a)

/-- **Stationary episodic Markov decision process.** The stage Markov decision
processes `stages : Fin H → MDP S A ℝ` of an episodic MDP are stationary, or
time-homogeneous, when one Markov decision process gives the reward and the
transition probabilities of every stage: `stages h = M₀` for all `h`, so
`P_1 = … = P_H = P` and `r_1 = … = r_H = r`.

Source: C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, footnote 2; M. G. Azar, I. Osband and R. Munos, *Minimax
Regret Bounds for Reinforcement Learning*, ICML 2017, PMLR 70, Section 2 and
Assumption 1. -/
public def IsStationary {S A : Type*} {H : ℕ} (stages : Fin H → MDP S A ℝ) : Prop :=
  ∃ M₀ : MDP S A ℝ, ∀ h, stages h = M₀

/-- **Bellman optimality for tabular episodic MDPs.** Let the stages
`stages : Fin H → MDP S A ℝ` of a tabular episodic MDP on finite states `S` and a
finite nonempty set of actions `A` with horizon `H ≥ 1` have stochastic transition
probabilities and rewards in `[0, 1]`. Write `V_h^π` (`h ≤ H`) and `Q_h^π` (`h < H`)
for the value and the action value of a deterministic Markov policy
`π : Fin H → S → A`, and `V_h^⋆` and `Q_h^⋆` for the optimal value and the optimal
action value, the suprema over the policies. Then:

1. `Q_h^π = r_h + P_h V_{h+1}^π`, that is,
   `Q_h^π(x, a) = r_h(x, a) + ∑_y P_h(y ∣ x, a) V_{h+1}^π(y)` for all `h < H`, `x`
   and `a`;
2. `V_h^π(x) = Q_h^π(x, π_h(x))` for all `h < H` and `x`;
3. `V_H^π(x) = 0` for every `x`;
4. `0 ≤ V_h^π(x) ≤ H - h` for all `h ≤ H` and `x`;
5. `V_H^⋆(x) = 0` for every `x`;
6. `Q_h^⋆ = r_h + P_h V_{h+1}^⋆`, that is,
   `Q_h^⋆(x, a) = r_h(x, a) + ∑_y P_h(y ∣ x, a) V_{h+1}^⋆(y)` for all `h < H`, `x`
   and `a`;
7. `V_h^⋆(x) = max_{a ∈ A} Q_h^⋆(x, a)` for all `h < H` and `x`, the maximum written
   as the supremum over the finite nonempty set `A`;
8. no policy beats the optimal value: `V_h^π(x) ≤ V_h^⋆(x)` for every `π`, `h` and
   `x`;
9. every policy `π` greedy for `Q^⋆` at every stage, with
   `Q_h^⋆(x, a) ≤ Q_h^⋆(x, π_h(x))` for all `h < H`, `x` and `a`, attains the optimal
   value at every stage and state: `V_h^π(x) = V_h^⋆(x)` for all `h ≤ H` and `x`.

Stages are numbered from `0`: stage `h` here is stage `h + 1` with the stages
numbered `1, …, H`. With that numbering, parts 3 and 5 read `V_{H+1} ≡ 0`, part 4
reads `0 ≤ V_h^π ≤ H - h + 1`, and parts 6 and 7 are the recursion for
`h = H, H - 1, …, 1`. The actions are nonempty so the maxima are attained;
`S = |S|` and `A = |A|` are `Fintype.card S` and `Fintype.card A`.

Source: C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018, Section 2, Eq. (2.1), for parts 1 to 3 and 5 to 7, with
the stages numbered `1, …, H`; no cited source states the bound (part 4), which
follows from the rewards lying in `[0, 1]`, or that a greedy policy attains the
optimum (part 9): Jin et al. state that some policy attains `V_h^⋆(x)` for every `x`
and `h`, as do M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for
Reinforcement Learning*, ICML 2017, PMLR 70, Section 2, for one transition
distribution. -/
public theorem_wanted bellman_optimality
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 1 ≤ H)
    (stages : Fin H → MDP S A ℝ)
    (hStoch : ∀ h, (stages h).Stochastic)
    (hReward : ∀ h s a, 0 ≤ (stages h).reward s a ∧ (stages h).reward s a ≤ 1) :
    (∀ π : Fin H → S → A,
      (∀ h x a, policyActionValue stages π h x a =
        (stages h).reward x a + ∑ y, (stages h).prob x a y * policyValue stages π h.succ y) ∧
      (∀ h x, policyValue stages π h.castSucc x =
        policyActionValue stages π h x (π h x)) ∧
      (∀ x, policyValue stages π (Fin.last H) x = 0) ∧
      (∀ h x, 0 ≤ policyValue stages π h x ∧ policyValue stages π h x ≤ H - h.val)) ∧
    (∀ x, optimalValue stages (Fin.last H) x = 0) ∧
    (∀ h x a, optimalActionValue stages h x a =
      (stages h).reward x a + ∑ y, (stages h).prob x a y * optimalValue stages h.succ y) ∧
    (∀ h x, optimalValue stages h.castSucc x =
      Finset.univ.sup' Finset.univ_nonempty (optimalActionValue stages h x)) ∧
    (∀ π h x, policyValue stages π h x ≤ optimalValue stages h x) ∧
    (∀ π : Fin H → S → A,
      (∀ h x a, optimalActionValue stages h x a ≤
        optimalActionValue stages h x (π h x)) →
      ∀ h x, policyValue stages π h x = optimalValue stages h x)

end Cslib.Algorithms.Lean.MarkovDecision.EpisodicMDP
