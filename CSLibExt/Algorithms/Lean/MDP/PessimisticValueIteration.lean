/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman
public import CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Pessimistic value iteration

This file formalizes the offline episodic setting and the meta-algorithm PEVI (pessimistic value
iteration) of Jin, Yang and Wang, for finitely many states and actions. The episodic Markov
decision process is a `CountableEpisodicMDP S A H` with a finite type of states `S`
(`[Fintype S]`) and its finite type of actions `A`: at each stage `h : Fin H` a reward
`M.reward h x a ∈ [0, 1]` and transition probabilities `M.trans h x a : PMF S`. The Markov
decision process of stage `h` is `MDP.ofPMF (M.reward h) (M.trans h)`, and its undiscounted
Q-value `qValue … 1 f x a` is the Bellman backup
`(𝔹_h f)(x, a) = r_h(x, a) + ∑_{x'} P_h(x' | x, a) f(x')`. Policies are families
`π : Fin H → StochasticPolicy S A` of stochastic policies, and the inner product
`⟨Q(x, ·), π(· | x)⟩_A` is `StochasticPolicy.expect π Q x = ∑ a, π(a | x) Q(x, a)`. Stages are
numbered from `0`: stage `h : Fin H` is the stage `h + 1` of the numbering `1, …, H`, values are
indexed by `Fin (H + 1)`, and `Fin.last H` is the stage `H + 1` that follows the last.

## Main definitions

* `CountableEpisodicMDP.stochValue M π h x`: the value `V^π_h(x)` of a policy `π`, defined by the
  backward recursion `V^π_{H+1} = 0`, `V^π_h(x) = ∑ a, π_h(a | x) (𝔹_h V^π_{h+1})(x, a)`.
* `CountableEpisodicMDP.subOpt M π x`: the suboptimality
  `SubOpt(π; x) = sup_{π'} V^{π'}_1(x) - V^π_1(x)`.
* `CountableEpisodicMDP.IsCompliant M P x a r`, for countably many states and every set of states
  and of actions measurable: maps `x`, `a`, `r` on a measure space `(Ω, P)`, the states, actions
  and rewards of `K` trajectories, form a dataset compliant with `M` (Definition 2.1 of Jin, Yang
  and Wang): for every step `h`, trajectory `τ` and measurable set `B`, the conditional
  expectation of the indicator of `(r^τ_h, x^τ_{h+1}) ∈ B` given the pairs `(x^j_h, a^j_h)`,
  `j ≤ τ`, and `(r^j_h, x^j_{h+1})`, `j < τ`, is almost everywhere the probability of `B` under
  the law of `(r_h(s_h, a_h), s_{h+1})` in `M` given `(s_h, a_h) = (x^τ_h, a^τ_h)`. For a
  probability measure `P` and measurable data, this says that, conditional on those pairs,
  `(r^τ_h, x^τ_{h+1})` has that law. Nothing is required of the actions.
* `CountableEpisodicMDP.IsUncertaintyQuantifier M P ξ V backup Γ`: `ξ ∈ (0, 1)`, and the
  penalties `Γ_h` bound the errors `|(𝔹̂_h V̂_{h+1})(x, a) - (𝔹_h V̂_{h+1})(x, a)|` of the
  estimated backups at every state, action and stage on an event of `P`-measure at least `1 - ξ`
  (Definition 4.1).
* `IsPessimisticValueIteration est pen V Q π`: `V`, `Q` and `π` are the estimates and the
  policies of a run of Algorithm 1: `V̂_{H+1} = 0` and, for `h = H, …, 1`,
  `Q̂_h = min{𝔹̂_h V̂_{h+1} - Γ_h, H - h + 1}⁺`, `π̂_h(· | x)` maximizes
  `⟨Q̂_h(x, ·), π_h(· | x)⟩_A` and `V̂_h(x) = ⟨Q̂_h(x, ·), π̂_h(· | x)⟩_A`. Its output
  `Pess(D)` is `π`. The estimated backups `est` and the penalties `pen` are those the algorithm
  builds from the dataset, which enters only through them.

## Main results

* `CountableEpisodicMDP.stochValue_natAdd_eq_sum`: the values are expected sums of rewards. For a
  horizon `k + H`, the value `V^π_{k+1}(x)` is the expectation of `∑_{h=k+1}^{k+H} r_h(x_h, a_h)`
  over the states and actions `x_{k+1} = x, a_{k+1}, …, a_{k+H}, x_{k+H+1}` that `π` generates
  from `x` at the stage `k + 1`, equation (2.1) of Jin, Yang and Wang.
* `CountableEpisodicMDP.exists_stochValue_eq_iSup`: when there is an action, some policy `π⋆` is
  optimal: `V^π_h(x) ≤ V^{π⋆}_h(x)` for all `π`, `h` and `x`. So `V^{π⋆}_h(x)` is the optimal
  value `V⋆_h(x) = sup_π V^π_h(x)`, `V⋆_{H+1} = 0`, and
  `SubOpt(π; x) = V^{π⋆}_1(x) - V^π_1(x)`.
* `CountableEpisodicMDP.isCompliant_behaviorLaw`: with every set of states and of actions
  measurable, `K` independent trajectories of a fixed behavior policy `μ` from an initial law `ρ`
  (`behaviorLaw`), with the rewards of `M`, form a dataset compliant with `M`.
* `exists_isPessimisticValueIteration`: when there are finitely many actions and at least one,
  every choice of estimated backups and penalties has a run of the algorithm whose policies are
  point masses on actions maximizing `Q̂_h(x, ·)`; so the maximization has a solution at every
  stage and state, and the algorithm is defined.

## Other results

* `CountableEpisodicMDP.stochValue_last` and `CountableEpisodicMDP.stochValue_castSucc`: the
  recursion that defines `stochValue`.
* `CountableEpisodicMDP.trajectoryWeight_nonneg` and `CountableEpisodicMDP.sum_trajectoryWeight`:
  the weights `ρ(x_1) ∏_h π_h(a_h | x_h) P_h(x_{h+1} | x_h, a_h)` of the sequences of states and
  actions (`trajectoryWeight`) are nonnegative and sum to `1`; so `behaviorLaw`, their product over
  `K` independent trajectories of a behavior policy, is a probability mass function.
* `CountableEpisodicMDP.sum_trajectoryWeight_mul_return` and
  `CountableEpisodicMDP.stochValue_zero_eq_sum`: the first stage of `stochValue_natAdd_eq_sum`,
  averaged over an initial law `ρ`, and from a state; `CountableEpisodicMDP.stochValue_eq_sum`:
  `stochValue_natAdd_eq_sum` at a stage `h`, for `h + k = H`.
* `CountableEpisodicMDP.stochValue_ofDet`, `CountableEpisodicMDP.stochValue_le_optimalValue` and
  `CountableEpisodicMDP.iSup_stochValue_eq_optimalValue`: the values of the deterministic Markov
  policies of `CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP`. The value of the point masses of a
  deterministic Markov policy `π` is its value `CountableEpisodicMDP.value M π`, no stochastic
  policy beats the optimal value `CountableEpisodicMDP.optimalValue` over the deterministic Markov
  policies, and, when there is an action, the supremum of the values of the stochastic policies is
  that optimal value.
* `CountableEpisodicMDP.measurableSet_uncertaintyEvent`: the event `E` of the uncertainty
  quantifier, `CountableEpisodicMDP.uncertaintyEvent`, is measurable when the estimates, the
  estimated backups and the penalties are measurable functions on `Ω`.

## Implementation notes

The optimal policy of `exists_stochValue_eq_iSup` is the point masses of an optimal deterministic
Markov policy (`CountableEpisodicMDP.exists_value_eq_optimalValue`). The values are defined by
their backward recursion, the Bellman equation that Jin, Yang and Wang derive from their definition
as expected sums of rewards, and `stochValue_natAdd_eq_sum` proves that they are those expected
sums: by induction on the horizon, splitting a sequence of states and actions into its first state
and action and the rest (`Fin.consEquiv`). With finitely many states and actions every function of
the state is measurable, and `measurableSet_uncertaintyEvent` shows that the event `E` is
measurable as soon as the estimates are measurable functions of the data, as the measurability
remarks of the blueprint page on pessimistic value iteration ask; the source does not discuss the
measurability of the estimates or of the event `E`. The dataset is given by maps on a measure
space, the setting of conditional expectations (`MeasureTheory.condExp`); the state `x^τ_{H+1}`
after the last action is part of the data, since the compliance condition at step `H` refers to it.
The proof of `isCompliant_behaviorLaw` checks the defining property of the conditional expectation
(`ae_eq_condExp_of_forall_setIntegral_eq`) on the finite space of outcomes: the observations
depend on the trajectory `τ` only through its state and action at the step, the other
trajectories are independent of it, and summing the weight of a trajectory over its states and
actions after that step (`Fin.snocEquiv`) leaves the transition probabilities of the step.

## References

* Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, Proceedings of
  the 38th International Conference on Machine Learning, PMLR 139:5084–5096 (2021);
  arXiv:2012.15085v3. Section 2.1 (the episodic MDP, the values (2.1), the Bellman operator (2.4),
  the optimal policy and values (2.5) and the suboptimality (2.6)), Section 2.2 (Definition 2.1,
  Assumption 2.2 and the remark that a fixed behavior policy is a special case) and Section 4.1
  (Definition 4.1 and Algorithm 1), with the same numbers in both versions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} {H : ℕ}

namespace Simplex.StochasticPolicy

-- The average of `Q(x, ·)` under the point mass at `σ x` is `Q(x, σ x)`.
private theorem expect_ofDet [Fintype A] (σ : S → A) (Q : S × A → ℝ) (x : S) :
    (ofDet σ).expect Q x = Q (x, σ x) := by
  classical
  simp [expect, ofDet_prob]

-- An average of `Q(x, ·)` is at most any upper bound of `Q(x, ·)`.
private theorem expect_le_of_forall_le [Fintype A] (π : StochasticPolicy S A) {Q : S × A → ℝ}
    {x : S} {c : ℝ} (hQ : ∀ a, Q (x, a) ≤ c) : π.expect Q x ≤ c :=
  calc π.expect Q x = ∑ a, π.prob x a * Q (x, a) := rfl
    _ ≤ ∑ a, π.prob x a * c :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hQ a) (π.prob_nonneg x a)
    _ = c := by rw [← Finset.sum_mul, π.sum_prob, one_mul]

-- Averages under a fixed policy are monotone in the averaged function.
private theorem expect_mono [Fintype A] (π : StochasticPolicy S A) {Q Q' : S × A → ℝ} {x : S}
    (hQ : ∀ a, Q (x, a) ≤ Q' (x, a)) : π.expect Q x ≤ π.expect Q' x :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hQ a) (π.prob_nonneg x a)

end Simplex.StochasticPolicy

open Simplex Simplex.StochasticPolicy

namespace CountableEpisodicMDP

/-! ### Values, optimal policies and suboptimality -/

section Value

variable [Fintype S] [Fintype A]

/-- **Value of a stochastic policy in an episodic MDP.** Let $M$ be an episodic Markov decision
process with a finite set of states $S$, a finite set of actions $A$ and horizon $H$, with rewards
$r_h(x, a) \in [0, 1]$ and transition probabilities $P_h(x' \mid x, a)$ at the stages
$h = 1, \ldots, H$, and let $\pi = (\pi_h)_{h=1}^{H}$ be a stochastic Markov policy, which gives
each stage $h$ and state $x$ a probability vector $\pi_h(\cdot \mid x)$ on $A$. The values
$V^\pi_h : S \to \mathbb{R}$ of $\pi$, for $h = 1, \ldots, H + 1$, are defined backwards by
$V^\pi_{H+1} = 0$ and

$$V^\pi_h(x) = \sum_{a \in A} \pi_h(a \mid x)\, (\mathbb{B}_h V^\pi_{h+1})(x, a),$$

where $(\mathbb{B}_h f)(x, a) = r_h(x, a) + \sum_{x' \in S} P_h(x' \mid x, a)\, f(x')$ is the
Bellman operator of stage $h$, the undiscounted Q-value of the Markov decision process of that
stage. The stages are numbered from $0$: `stochValue M π h` is $V^\pi_{h+1}$, and `Fin.last H` is
the stage $H + 1$.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.1, which defines $V^\pi_h(x)$ as the expected
sum $\mathbb{E}_\pi[\sum_{i=h}^{H} r_i(s_i, a_i) \mid s_h = x]$ along the trajectory that $\pi$
generates (equation (2.1)) and derives this recursion from it, with the Bellman operator of
equation (2.4); here the recursion is the definition. -/
noncomputable def stochValue (M : CountableEpisodicMDP S A H)
    (π : Fin H → StochasticPolicy S A) : Fin (H + 1) → S → ℝ :=
  Fin.reverseInduction (motive := fun _ => S → ℝ) (fun _ => 0) fun h V =>
    (π h).expect fun p => qValue (MDP.ofPMF (M.reward h) (M.trans h)) 1 V p.1 p.2

/-- **Suboptimality of a stochastic policy in an episodic MDP.** Let $M$ be an episodic Markov
decision process with a finite set of states, a finite set of actions and horizon $H$, with
rewards $r_h(x, a) \in [0, 1]$ and transition probabilities $P_h(x' \mid x, a)$, and let
$V^\pi_h$ be the values of its stochastic Markov policies $\pi$ (`stochValue`). The suboptimality
of a policy $\pi$ from the state $x$ is

$$\mathrm{SubOpt}(\pi; x) = \sup_{\pi'} V^{\pi'}_1(x) - V^\pi_1(x),$$

the supremum running over all stochastic Markov policies $\pi'$: the optimal value from $x$ at the
first stage minus the value of $\pi$ there.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.1, equation (2.6), which writes
$\mathrm{SubOpt}(\pi; x) = V^{\pi^*}_1(x) - V^\pi_1(x)$ for the optimal policy $\pi^*$. -/
noncomputable def subOpt (M : CountableEpisodicMDP S A H) (π : Fin H → StochasticPolicy S A)
    (x : S) : ℝ :=
  (⨆ π' : Fin H → StochasticPolicy S A, M.stochValue π' 0 x) - M.stochValue π 0 x

variable (M : CountableEpisodicMDP S A H)

@[simp] theorem stochValue_last (π : Fin H → StochasticPolicy S A) (x : S) :
    M.stochValue π (Fin.last H) x = 0 := by
  simp [stochValue]

theorem stochValue_castSucc (π : Fin H → StochasticPolicy S A) (h : Fin H) (x : S) :
    M.stochValue π h.castSucc x = (π h).expect
      (fun p => qValue (MDP.ofPMF (M.reward h) (M.trans h)) 1 (M.stochValue π h.succ) p.1 p.2)
        x := by
  simp [stochValue]

-- The value of the point masses of a deterministic Markov policy `π` is the value
-- `CountableEpisodicMDP.value M π` of `π`.
theorem stochValue_ofDet (π : Fin H → S → A) (h : Fin (H + 1)) (x : S) :
    M.stochValue (fun h => ofDet (π h)) h x = M.value π h x := by
  induction h using Fin.reverseInduction generalizing x with
  | last => rw [stochValue_last, value_last]
  | cast h ih =>
    rw [stochValue_castSucc, expect_ofDet, value_castSucc, actionValue_eq]
    simp only [qValue, MDP.ofPMF, one_mul, ih]

section Optimal

variable [Nonempty A]

-- No stochastic policy beats the optimal value `CountableEpisodicMDP.optimalValue` over the
-- deterministic Markov policies.
theorem stochValue_le_optimalValue (π : Fin H → StochasticPolicy S A) (h : Fin (H + 1)) (x : S) :
    M.stochValue π h x ≤ M.optimalValue h x := by
  induction h using Fin.reverseInduction generalizing x with
  | last => rw [stochValue_last, optimalValue_last]
  | cast h ih =>
    rw [stochValue_castSucc, optimalValue_castSucc_eq_bellman]
    refine ((π h).expect_mono (Q' := fun p =>
        qValue (MDP.ofPMF (M.reward h) (M.trans h)) 1 (M.optimalValue h.succ) p.1 p.2) fun a =>
      qValue_mono (MDP.stochastic_ofPMF (M.reward h) (M.trans h)) zero_le_one ih x a).trans ?_
    exact (π h).expect_le_of_forall_le fun a => Finset.le_sup' _ (Finset.mem_univ a)

-- The supremum of the values of the stochastic policies is the optimal value
-- `CountableEpisodicMDP.optimalValue` over the deterministic Markov policies.
theorem iSup_stochValue_eq_optimalValue (h : Fin (H + 1)) (x : S) :
    ⨆ π : Fin H → StochasticPolicy S A, M.stochValue π h x = M.optimalValue h x := by
  obtain ⟨π, hπ⟩ := M.exists_value_eq_optimalValue
  refine le_antisymm (ciSup_le fun π' => M.stochValue_le_optimalValue π' h x) ?_
  rw [← hπ h x, ← M.stochValue_ofDet π h x]
  exact le_ciSup ⟨M.optimalValue h x, by
    rintro _ ⟨π', rfl⟩
    exact M.stochValue_le_optimalValue π' h x⟩ _

/-- **Optimal stochastic policies of a finite episodic MDP.** Let $M$ be an episodic Markov
decision process with a finite set of states $S$, a finite nonempty set of actions $A$ and horizon
$H$, with rewards $r_h(x, a) \in [0, 1]$ and transition probabilities $P_h(x' \mid x, a)$, and let
$V^\pi_h$ be the values of its stochastic Markov policies $\pi$ (`stochValue`). Then some
stochastic Markov policy $\pi^*$ is optimal: $V^\pi_h(x) \le V^{\pi^*}_h(x)$ for every policy
$\pi$, stage $h = 1, \ldots, H + 1$ and state $x$. So $V^{\pi^*}_h(x)$ is the optimal value
$V^*_h(x) = \sup_\pi V^\pi_h(x)$ for every stage $h$ and state $x$, $V^*_{H+1} = 0$, and the
suboptimality of every policy $\pi$ from every state $x$ is
$\mathrm{SubOpt}(\pi; x) = V^{\pi^*}_1(x) - V^\pi_1(x)$. The stages are numbered from $0$, as in
`stochValue`.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.1, which writes $\pi^*$ and $V^*_h$ for the
optimal policy and value functions and states $V^*_{H+1} = 0$ with the Bellman optimality equation
(2.5), and $\mathrm{SubOpt}(\pi; x) = V^{\pi^*}_1(x) - V^\pi_1(x)$ (equation (2.6)); it does not
prove that an optimal policy exists. -/
theorem exists_stochValue_eq_iSup :
    ∃ πstar : Fin H → StochasticPolicy S A,
      (∀ π h x, M.stochValue π h x ≤ M.stochValue πstar h x) ∧
      (∀ h x, M.stochValue πstar h x = ⨆ π, M.stochValue π h x) ∧
      (∀ x, ⨆ π : Fin H → StochasticPolicy S A, M.stochValue π (Fin.last H) x = 0) ∧
      ∀ π x, M.subOpt π x = M.stochValue πstar 0 x - M.stochValue π 0 x := by
  obtain ⟨π, hπ⟩ := M.exists_value_eq_optimalValue
  have hopt : ∀ h x, M.stochValue (fun h => ofDet (π h)) h x = M.optimalValue h x :=
    fun h x => (M.stochValue_ofDet π h x).trans (hπ h x)
  refine ⟨fun h => ofDet (π h), fun π' h x => ?_, fun h x => ?_, fun x => ?_, fun π' x => ?_⟩
  · rw [hopt]
    exact M.stochValue_le_optimalValue π' h x
  · rw [hopt, M.iSup_stochValue_eq_optimalValue]
  · rw [M.iSup_stochValue_eq_optimalValue, optimalValue_last]
  · rw [subOpt, M.iSup_stochValue_eq_optimalValue, hopt]

end Optimal

end Value

/-! ### Trajectories and expected sums of rewards -/

section Chain

-- The weight `∏_{i < n} k_i(x_i, a_i, x_{i+1})` of the states `x_0, …, x_n` and the actions
-- `a_0, …, a_{n-1}` of a sequence `t = (x, a)`.
private noncomputable def chainWeight {n : ℕ} (k : Fin n → S → A → S → ℝ)
    (t : (Fin (n + 1) → S) × (Fin n → A)) : ℝ :=
  ∏ i, k i (t.1 i.castSucc) (t.2 i) (t.1 i.succ)

-- Extending a sequence of states and actions by an action and a state: `Fin.snocEquiv` on the
-- states and on the actions.
private def chainSnoc {n : ℕ} :
    ((Fin (n + 1) → S) × (Fin n → A)) × (A × S) ≃ (Fin (n + 2) → S) × (Fin (n + 1) → A) :=
  ((Equiv.refl ((Fin (n + 1) → S) × (Fin n → A))).prodCongr (Equiv.prodComm A S)).trans <|
    (Equiv.prodProdProdComm (Fin (n + 1) → S) (Fin n → A) S A).trans <|
      ((Equiv.prodComm (Fin (n + 1) → S) S).prodCongr (Equiv.prodComm (Fin n → A) A)).trans <|
        (Fin.snocEquiv fun _ => S).prodCongr (Fin.snocEquiv fun _ => A)

private theorem chainSnoc_apply {n : ℕ} (t : (Fin (n + 1) → S) × (Fin n → A)) (b : A) (y : S) :
    chainSnoc (t, (b, y)) =
      (Fin.snoc (α := fun _ => S) t.1 y, Fin.snoc (α := fun _ => A) t.2 b) :=
  rfl

private theorem chainWeight_chainSnoc {n : ℕ} (k : Fin (n + 1) → S → A → S → ℝ)
    (t : (Fin (n + 1) → S) × (Fin n → A)) (b : A) (y : S) :
    chainWeight k (chainSnoc (t, (b, y))) =
      chainWeight (fun i => k i.castSucc) t * k (Fin.last n) (t.1 (Fin.last n)) b y := by
  simp only [chainWeight, chainSnoc_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.succ_castSucc, Fin.snoc_last, Fin.succ_last]

private theorem chainSnoc_zero {n : ℕ} (t : (Fin (n + 1) → S) × (Fin n → A)) (p : A × S) :
    (chainSnoc (t, p)).1 0 = t.1 0 :=
  Fin.snoc_castSucc (α := fun _ => S) (p := t.1) (x := p.2) (i := 0)

-- A sequence of states and actions as its first state and action and the sequence after them:
-- `Fin.consEquiv` on the states and on the actions.
private def consSplit {n : ℕ} :
    (S × A) × ((Fin (n + 1) → S) × (Fin n → A)) ≃ (Fin (n + 2) → S) × (Fin (n + 1) → A) :=
  (Equiv.prodProdProdComm S A (Fin (n + 1) → S) (Fin n → A)).trans
    ((Fin.consEquiv fun _ => S).prodCongr (Fin.consEquiv fun _ => A))

private theorem consSplit_apply {n : ℕ} (x : S) (a : A) (t : (Fin (n + 1) → S) × (Fin n → A)) :
    consSplit ((x, a), t) =
      (Fin.cons (α := fun _ => S) x t.1, Fin.cons (α := fun _ => A) a t.2) :=
  rfl

variable [Fintype S] [Fintype A]

private theorem sum_chainSnoc {n : ℕ} (F : (Fin (n + 2) → S) × (Fin (n + 1) → A) → ℝ) :
    ∑ t, F t = ∑ t : (Fin (n + 1) → S) × (Fin n → A), ∑ p : A × S, F (chainSnoc (t, p)) := by
  rw [← chainSnoc.sum_comp, Fintype.sum_prod_type]

private theorem sum_consSplit {n : ℕ} (F : (Fin (n + 2) → S) × (Fin (n + 1) → A) → ℝ) :
    ∑ t, F t = ∑ x, ∑ a, ∑ t : (Fin (n + 1) → S) × (Fin n → A), F (consSplit ((x, a), t)) := by
  rw [← consSplit.sum_comp, Fintype.sum_prod_type]
  exact Fintype.sum_prod_type _

-- Summing a chain against a function of its first state integrates the rest out.
private theorem sum_chainWeight {n : ℕ} (k : Fin n → S → A → S → ℝ)
    (hk : ∀ i x, ∑ a, ∑ y, k i x a y = 1) (f : S → ℝ) :
    ∑ t : (Fin (n + 1) → S) × (Fin n → A), f (t.1 0) * chainWeight k t = ∑ x, f x := by
  induction n with
  | zero =>
    rw [← (Equiv.prodUnique (Fin 1 → S) (Fin 0 → A)).symm.sum_comp,
      ← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [chainWeight]
  | succ n ih =>
    rw [sum_chainSnoc, ← ih (fun i => k i.castSucc) (fun i x => hk _ x)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [chainSnoc_zero, chainWeight_chainSnoc]
    calc
      _ = f (t.1 0) * chainWeight (fun i => k i.castSucc) t *
          ∑ b, ∑ y, k (Fin.last n) (t.1 (Fin.last n)) b y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hk, mul_one]

-- If the state after the step `h` averages `G` to `0` against `k_h`, then so does the chain.
private theorem sum_chainWeight_step {n : ℕ} (k : Fin n → S → A → S → ℝ)
    (hk : ∀ i x, ∑ a, ∑ y, k i x a y = 1) (f : S → ℝ) (h : Fin n) (G : S → A → S → ℝ)
    (hG : ∀ x a, ∑ y, k h x a y * G x a y = 0) :
    ∑ t : (Fin (n + 1) → S) × (Fin n → A),
      f (t.1 0) * chainWeight k t * G (t.1 h.castSucc) (t.2 h) (t.1 h.succ) = 0 := by
  induction n with
  | zero => exact h.elim0
  | succ n ih =>
    rw [sum_chainSnoc]
    induction h using Fin.lastCases with
    | last =>
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [chainSnoc_zero, chainWeight_chainSnoc]
      simp only [chainSnoc_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]
      refine Finset.sum_eq_zero fun b _ => ?_
      calc
        _ = f (t.1 0) * chainWeight (fun i => k i.castSucc) t *
            ∑ y, k (Fin.last n) (t.1 (Fin.last n)) b y * G (t.1 (Fin.last n)) b y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        _ = 0 := by rw [hG, mul_zero]
    | cast h =>
      rw [← mul_zero (1 : ℝ), ← ih (fun i => k i.castSucc) (fun i x => hk _ x) h hG,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [chainSnoc_zero, chainWeight_chainSnoc]
      simp only [chainSnoc_apply, Fin.snoc_castSucc, Fin.succ_castSucc]
      calc
        _ = f (t.1 0) * chainWeight (fun i => k i.castSucc) t *
            G (t.1 h.castSucc) (t.2 h) (t.1 h.succ) *
              ∑ b, ∑ y, k (Fin.last n) (t.1 (Fin.last n)) b y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        _ = _ := by rw [hk, mul_one, one_mul]

end Chain

section Trajectory

variable [Fintype S] [Fintype A]

-- The weight `ρ(x_0) ∏_{h < H} π_h(a_h | x_h) P_h(x_{h+1} | x_h, a_h)` of a sequence `t = (x, a)`
-- of states and actions from the initial law `ρ` under the policy `π`.
noncomputable def trajectoryWeight (M : CountableEpisodicMDP S A H) (ρ : PMF S)
    (π : Fin H → StochasticPolicy S A) (t : (Fin (H + 1) → S) × (Fin H → A)) : ℝ :=
  (ρ (t.1 0)).toReal * ∏ h, (π h).prob (t.1 h.castSucc) (t.2 h) *
    (M.trans h (t.1 h.castSucc) (t.2 h) (t.1 h.succ)).toReal

private theorem trajectoryWeight_eq (M : CountableEpisodicMDP S A H) (ρ : PMF S)
    (π : Fin H → StochasticPolicy S A) (t : (Fin (H + 1) → S) × (Fin H → A)) :
    M.trajectoryWeight ρ π t = (ρ (t.1 0)).toReal *
      chainWeight (fun h x a y => (π h).prob x a * (M.trans h x a y).toReal) t :=
  rfl

private theorem trajectoryKernel_sum (M : CountableEpisodicMDP S A H)
    (π : Fin H → StochasticPolicy S A) (h : Fin H) (x : S) :
    ∑ a, ∑ y, (π h).prob x a * (M.trans h x a y).toReal = 1 := by
  simp_rw [← Finset.mul_sum]
  conv_lhs => enter [2, a, 2]; rw [show (∑ y, (M.trans h x a y).toReal) = 1 from
    (isRowStochastic_ofPMF (M.trans h x)).2 a]
  simpa using (π h).sum_prob x

-- Trajectory weights are nonnegative.
theorem trajectoryWeight_nonneg (M : CountableEpisodicMDP S A H) (ρ : PMF S)
    (π : Fin H → StochasticPolicy S A) (t : (Fin (H + 1) → S) × (Fin H → A)) :
    0 ≤ M.trajectoryWeight ρ π t :=
  mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun h _ =>
    mul_nonneg ((π h).prob_nonneg _ _) ENNReal.toReal_nonneg)

-- The weights of all sequences of states and actions sum to `1`.
theorem sum_trajectoryWeight (M : CountableEpisodicMDP S A H) (ρ : PMF S)
    (π : Fin H → StochasticPolicy S A) : ∑ t, M.trajectoryWeight ρ π t = 1 := by
  simp_rw [trajectoryWeight_eq]
  rw [sum_chainWeight _ (M.trajectoryKernel_sum π) fun x => (ρ x).toReal]
  exact (isRowStochastic_ofPMF fun _ : Unit => ρ).2 ()

-- The process from the second stage on.
private def tail (M : CountableEpisodicMDP S A (H + 1)) : CountableEpisodicMDP S A H where
  reward h := M.reward h.succ
  reward_mem_Icc h := M.reward_mem_Icc h.succ
  trans h := M.trans h.succ

private theorem stochValue_succ (M : CountableEpisodicMDP S A (H + 1))
    (π : Fin (H + 1) → StochasticPolicy S A) (h : Fin (H + 1)) :
    M.stochValue π h.succ = M.tail.stochValue (fun i => π i.succ) h := by
  induction h using Fin.reverseInduction with
  | last => funext x; simp
  | cast i ih =>
    funext x
    rw [Fin.succ_castSucc, stochValue_castSucc, stochValue_castSucc, ih]
    rfl

private theorem trajectoryWeight_consSplit (M : CountableEpisodicMDP S A (H + 1)) (ρ : PMF S)
    (π : Fin (H + 1) → StochasticPolicy S A) (x : S) (a : A)
    (t : (Fin (H + 1) → S) × (Fin H → A)) :
    M.trajectoryWeight ρ π (consSplit ((x, a), t)) = (ρ x).toReal * (π 0).prob x a *
      M.tail.trajectoryWeight (M.trans 0 x a) (fun i => π i.succ) t := by
  simp only [trajectoryWeight, consSplit_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
    Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, tail]
  ring

private theorem sum_reward_consSplit (M : CountableEpisodicMDP S A (H + 1)) (x : S) (a : A)
    (t : (Fin (H + 1) → S) × (Fin H → A)) :
    ∑ h, M.reward h ((consSplit ((x, a), t)).1 h.castSucc) ((consSplit ((x, a), t)).2 h) =
      M.reward 0 x a + ∑ h, M.tail.reward h (t.1 h.castSucc) (t.2 h) := by
  simp only [consSplit_apply, Fin.sum_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
    ← Fin.succ_castSucc, tail]

private theorem sum_trajectoryWeight_mul_return_aux : ∀ (H : ℕ) (M : CountableEpisodicMDP S A H)
    (ρ : PMF S) (π : Fin H → StochasticPolicy S A),
    ∑ t, M.trajectoryWeight ρ π t * ∑ h, M.reward h (t.1 h.castSucc) (t.2 h) =
      ∑ x, (ρ x).toReal * M.stochValue π 0 x
  | 0, M, ρ, π => by
    have h0 : ∀ x, M.stochValue π 0 x = 0 := fun x => M.stochValue_last π x
    simp [h0]
  | H + 1, M, ρ, π => by
    have hV : ∀ x, M.stochValue π 0 x = ∑ a, (π 0).prob x a * (M.reward 0 x a +
        ∑ y, (M.trans 0 x a y).toReal * M.tail.stochValue (fun i => π i.succ) 0 y) := fun x => by
      rw [show (0 : Fin (H + 1 + 1)) = (0 : Fin (H + 1)).castSucc from rfl, stochValue_castSucc,
        stochValue_succ]
      simp only [StochasticPolicy.expect, qValue, MDP.ofPMF, one_mul]
    rw [sum_consSplit]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hV x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_trajectoryWeight_mul_return_aux H M.tail (M.trans 0 x a) (fun i => π i.succ)]
    have hw := M.tail.sum_trajectoryWeight (M.trans 0 x a) (fun i => π i.succ)
    calc ∑ t, M.trajectoryWeight ρ π (consSplit ((x, a), t)) * ∑ h,
          M.reward h ((consSplit ((x, a), t)).1 h.castSucc) ((consSplit ((x, a), t)).2 h)
        = (ρ x).toReal * (π 0).prob x a *
            ((∑ t, M.tail.trajectoryWeight (M.trans 0 x a) (fun i => π i.succ) t) *
                M.reward 0 x a +
              ∑ t, M.tail.trajectoryWeight (M.trans 0 x a) (fun i => π i.succ) t *
                ∑ h, M.tail.reward h (t.1 h.castSucc) (t.2 h)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [trajectoryWeight_consSplit, sum_reward_consSplit]
          ring
      _ = _ := by rw [hw]; ring

-- The first stage of `stochValue_natAdd_eq_sum`, averaged over an initial law `ρ`:
-- `∑_x ρ(x) V^π_1(x)` is the expected sum of the rewards along the trajectory of `π` from `ρ`.
theorem sum_trajectoryWeight_mul_return (M : CountableEpisodicMDP S A H) (ρ : PMF S)
    (π : Fin H → StochasticPolicy S A) :
    ∑ t, M.trajectoryWeight ρ π t * ∑ h, M.reward h (t.1 h.castSucc) (t.2 h) =
      ∑ x, (ρ x).toReal * M.stochValue π 0 x :=
  sum_trajectoryWeight_mul_return_aux H M ρ π

-- The first stage of `stochValue_natAdd_eq_sum`: `V^π_1(x)` is the expected sum of the rewards
-- along the trajectory of `π` from `x`.
theorem stochValue_zero_eq_sum (M : CountableEpisodicMDP S A H)
    (π : Fin H → StochasticPolicy S A) (x : S) :
    M.stochValue π 0 x = ∑ t, M.trajectoryWeight (PMF.pure x) π t *
      ∑ h, M.reward h (t.1 h.castSucc) (t.2 h) := by
  classical
  rw [sum_trajectoryWeight_mul_return,
    Finset.sum_eq_single x (fun y _ hy => by simp [PMF.pure_apply, hy]) (by simp)]
  simp [PMF.pure_apply]

-- The process of the last `H` stages of a process with horizon `k + H`.
private def dropFirst (k : ℕ) (M : CountableEpisodicMDP S A (k + H)) :
    CountableEpisodicMDP S A H where
  reward h := M.reward (Fin.natAdd k h)
  reward_mem_Icc h := M.reward_mem_Icc (Fin.natAdd k h)
  trans h := M.trans (Fin.natAdd k h)

private theorem stochValue_natAdd (k : ℕ) (M : CountableEpisodicMDP S A (k + H))
    (π : Fin (k + H) → StochasticPolicy S A) (h : Fin (H + 1)) :
    M.stochValue π (Fin.natAdd k h) =
      (M.dropFirst k).stochValue (fun i => π (Fin.natAdd k i)) h := by
  induction h using Fin.reverseInduction with
  | last =>
    funext x
    rw [Fin.natAdd_last, stochValue_last, stochValue_last]
  | cast i ih =>
    funext x
    rw [show Fin.natAdd k i.castSucc = (Fin.natAdd k i).castSucc from rfl, stochValue_castSucc,
      stochValue_castSucc, show (Fin.natAdd k i).succ = Fin.natAdd k i.succ from rfl, ih]
    rfl

/-- **Values of a finite episodic MDP are expected sums of rewards.** Let $M$ be an episodic Markov
decision process with a finite set of states $S$, a finite set of actions $A$ and horizon $k + H$,
for $k, H \in \mathbb{N}$, with rewards $r_h(x, a) \in [0, 1]$ and transition probabilities
$P_h(x' \mid x, a)$, let $\pi = (\pi_h)_{h=1}^{k+H}$ be a stochastic Markov policy, with values
$V^\pi_h$ (`stochValue`, defined by the backward recursion $V^\pi_{k+H+1} = 0$,
$V^\pi_h(x) = \sum_a \pi_h(a \mid x)\,(r_h(x, a) + \sum_{x'} P_h(x' \mid x, a)\, V^\pi_{h+1}(x'))$),
and let $x \in S$. Started in $x$ at the stage $k + 1$, the policy generates the states and
actions $x_{k+1} = x, a_{k+1}, x_{k+2}, \ldots, a_{k+H}, x_{k+H+1}$ with $a_h \sim
\pi_h(\cdot \mid x_h)$ and $x_{h+1} \sim P_h(\cdot \mid x_h, a_h)$, so that each sequence has the
probability $\mathbf{1}_{x_{k+1} = x} \prod_{h=k+1}^{k+H} \pi_h(a_h \mid x_h)\,
P_h(x_{h+1} \mid x_h, a_h)$. Then $V^\pi_{k+1}(x)$ is the expected sum of the rewards from the
stage $k + 1$ on:

$$V^\pi_{k+1}(x) = \sum_{x_{k+1}, a_{k+1}, \ldots, a_{k+H}, x_{k+H+1}}
\mathbf{1}_{x_{k+1} = x} \Big(\prod_{h=k+1}^{k+H} \pi_h(a_h \mid x_h)\,
P_h(x_{h+1} \mid x_h, a_h)\Big) \sum_{h=k+1}^{k+H} r_h(x_h, a_h)
= \mathbb{E}_\pi\Big[\sum_{h=k+1}^{k+H} r_h(s_h, a_h) \Bigm| s_{k+1} = x\Big].$$

The horizon is written $k + H$ to name the stage $k + 1$ and the $H$ stages from it on; for a
horizon $H'$ and a stage $1 \le j \le H' + 1$, take $k = j - 1$ and $H = H' - j + 1$. Stages are
numbered from $0$: `Fin.natAdd k h` is the stage $k + h + 1$, and the sequence is indexed from $0$.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.1, which defines $V^\pi_h(x)$ as this expected
sum (equation (2.1)) and states the Bellman equation that defines `stochValue` here. -/
theorem stochValue_natAdd_eq_sum (k : ℕ) (M : CountableEpisodicMDP S A (k + H))
    (π : Fin (k + H) → StochasticPolicy S A) (x : S) :
    M.stochValue π (Fin.natAdd k (0 : Fin (H + 1))) x = ∑ t : (Fin (H + 1) → S) × (Fin H → A),
      (PMF.pure x (t.1 0)).toReal * (∏ h, (π (Fin.natAdd k h)).prob (t.1 h.castSucc) (t.2 h) *
          (M.trans (Fin.natAdd k h) (t.1 h.castSucc) (t.2 h) (t.1 h.succ)).toReal) *
        ∑ h, M.reward (Fin.natAdd k h) (t.1 h.castSucc) (t.2 h) := by
  rw [stochValue_natAdd, stochValue_zero_eq_sum]
  rfl

-- `stochValue_natAdd_eq_sum` at a stage `h`, for `h + k = H`: `V^π_{h+1}(x)` is the expected sum
-- of the rewards of the `k` stages from the stage `h + 1` on.
theorem stochValue_eq_sum (M : CountableEpisodicMDP S A H) (π : Fin H → StochasticPolicy S A)
    (k h : ℕ) (hk : h + k = H) (x : S) :
    M.stochValue π ⟨h, by omega⟩ x = ∑ t : (Fin (k + 1) → S) × (Fin k → A),
      (PMF.pure x (t.1 0)).toReal *
        (∏ i : Fin k, (π ⟨h + i, by have := i.isLt; omega⟩).prob (t.1 i.castSucc) (t.2 i) *
          (M.trans ⟨h + i, by have := i.isLt; omega⟩ (t.1 i.castSucc) (t.2 i)
            (t.1 i.succ)).toReal) *
        ∑ i : Fin k, M.reward ⟨h + i, by have := i.isLt; omega⟩ (t.1 i.castSucc) (t.2 i) := by
  subst hk
  have h0 : (⟨h, by omega⟩ : Fin (h + k + 1)) = Fin.natAdd h (0 : Fin (k + 1)) :=
    Fin.ext (by simp)
  rw [h0]
  exact M.stochValue_natAdd_eq_sum h π x

end Trajectory

/-! ### Compliant datasets -/

section Compliance

-- The observations of step `h` that the compliance condition for the trajectory `τ` conditions
-- on: the pairs `(x^j_h, a^j_h)` for `j ≤ τ` and `(r^j_h, x^j_{h+1})` for `j < τ`.
def stepObservations {Ω : Type*} {K : ℕ} (x : Fin K → Fin (H + 1) → Ω → S)
    (a : Fin K → Fin H → Ω → A) (r : Fin K → Fin H → Ω → ℝ) (h : Fin H) (τ : Fin K) (ω : Ω) :
    ({j : Fin K // j ≤ τ} → S × A) × ({j : Fin K // j < τ} → ℝ × S) :=
  (fun j => (x j h.castSucc ω, a j h ω), fun j => (r j h ω, x j h.succ ω))

variable [Countable S] [Finite A] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}

/-- **Dataset compliant with an episodic MDP.** Let $M$ be an episodic Markov decision process
with a countable set of states $S$, a finite set of actions $A$ and horizon $H$, with rewards
$r_h(x, a) \in [0, 1]$ and transition probabilities $P_h(\cdot \mid x, a)$ at the stages
$h = 1, \ldots, H$, every set of states and every set of actions being measurable. A dataset of
$K$ trajectories is given by maps on a measure space $(\Omega, P)$: states
$x^\tau_h : \Omega \to S$ for $h = 1, \ldots, H + 1$, and actions $a^\tau_h : \Omega \to A$ and
real rewards $r^\tau_h : \Omega \to \mathbb{R}$ for $h = 1, \ldots, H$, for each trajectory
$\tau = 1, \ldots, K$. It is compliant with $M$ if, for every step $h \le H$, every trajectory
$\tau \le K$ and every measurable set $B \subseteq \mathbb{R} \times S$,

$$\mathbb{E}_P\big[\mathbf{1}_B(r^\tau_h, x^\tau_{h+1}) \bigm| \mathcal{F}^\tau_h\big] =
\big(\delta_{r_h(x^\tau_h, a^\tau_h)} \otimes P_h(\cdot \mid x^\tau_h, a^\tau_h)\big)(B) \quad
P\text{-almost everywhere},$$

where $\mathcal{F}^\tau_h$ is the $\sigma$-algebra generated by the pairs $(x^j_h, a^j_h)$ with
$j \le \tau$ and $(r^j_h, x^j_{h+1})$ with $j < \tau$, and the left side is the conditional
expectation (Mathlib's `condExp`) of the indicator of the event
$(r^\tau_h, x^\tau_{h+1}) \in B$ given $\mathcal{F}^\tau_h$. For a probability measure $P$ and
measurable data, the left side is the conditional probability of that event, and the condition
says that, conditional on these pairs, $(r^\tau_h, x^\tau_{h+1})$ has the law of
$(r_h(s_h, a_h), s_{h+1})$ in $M$ given $(s_h, a_h) = (x^\tau_h, a^\tau_h)$. In general,
`condExp` is $0$ unless $\mathcal{F}^\tau_h$ is contained in the $\sigma$-algebra of $\Omega$, $P$
is $\sigma$-finite on it and the indicator is integrable. Nothing is required of the actions.
Trajectories and steps are numbered from $0$: `x τ h` is $x^{\tau+1}_{h+1}$; the state
$x^\tau_{H+1}$ after the last action is part of the data, since the condition at step $H$ refers
to it.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.2: Definition 2.1, equation (2.7), asks
$P_{\mathcal D}(r^\tau_h = r', x^\tau_{h+1} = x' \mid \{(x^j_h, a^j_h)\}_{j=1}^{\tau},
\{(r^j_h, x^j_{h+1})\}_{j=1}^{\tau-1}) = P(r_h(s_h, a_h) = r', s_{h+1} = x' \mid s_h = x^\tau_h,
a_h = a^\tau_h)$ for all $r' \in [0, 1]$ and $x' \in S$, and Assumption 2.2 and the discussion
after it note that the actions may be chosen arbitrarily, even adaptively. -/
def IsCompliant (M : CountableEpisodicMDP S A H) (P : Measure Ω)
    (x : Fin K → Fin (H + 1) → Ω → S) (a : Fin K → Fin H → Ω → A)
    (r : Fin K → Fin H → Ω → ℝ) : Prop :=
  ∀ (h : Fin H) (τ : Fin K) (B : Set (ℝ × S)), MeasurableSet B →
    P[{ω | (r τ h ω, x τ h.succ ω) ∈ B}.indicator (1 : Ω → ℝ) |
        MeasurableSpace.comap (stepObservations x a r h τ) inferInstance] =ᵐ[P]
      fun ω => ((Measure.dirac (M.reward h (x τ h.castSucc ω) (a τ h ω))).prod
        (M.trans h (x τ h.castSucc ω) (a τ h ω)).toMeasure B).toReal

end Compliance

/-! ### Data collected by a fixed behavior policy -/

section Behavior

variable [Fintype S] [Fintype A] (M : CountableEpisodicMDP S A H)

-- The law of `K` independent trajectories from the initial law `ρ` under the behavior policy `μ`:
-- the product of their weights.
noncomputable def behaviorLaw (ρ : PMF S) (μ : Fin H → StochasticPolicy S A) (K : ℕ) :
    PMF (Fin K → (Fin (H + 1) → S) × (Fin H → A)) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (∏ τ, M.trajectoryWeight ρ μ (ω τ))) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ =>
      Finset.prod_nonneg fun τ _ => M.trajectoryWeight_nonneg ρ μ (ω τ), ← Fintype.prod_sum]
    simp [M.sum_trajectoryWeight ρ μ]

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A]

-- Entries other than the `τ`-th of an insertion at `τ` do not depend on the inserted value.
private theorem insertNth_apply_of_ne {α : Type*} {k : ℕ} {τ j : Fin (k + 1)} (hj : j ≠ τ)
    (t t' : α) (ω : Fin k → α) :
    Fin.insertNth (α := fun _ => α) τ t ω j = Fin.insertNth (α := fun _ => α) τ t' ω j := by
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hj
  simp [Fin.insertNth_apply_succAbove]

/-- **Data collected by a fixed behavior policy are compliant with an episodic MDP.** Let $M$ be an
episodic Markov decision process with a finite set of states $S$, a finite set of actions $A$ and
horizon $H$, with rewards $r_h(x, a) \in [0, 1]$ and transition probabilities
$P_h(x' \mid x, a)$, every set of states and every set of actions being measurable. Let $\rho$ be
a probability distribution on $S$, let $\mu = (\mu_h)_{h=1}^{H}$ be a stochastic Markov policy,
the behavior policy, and let $K \in \mathbb{N}$. Collect $K$ independent trajectories, each from
a first state $x_1 \sim \rho$ by taking $a_h \sim \mu_h(\cdot \mid x_h)$ and observing
$x_{h+1} \sim P_h(\cdot \mid x_h, a_h)$ at the steps $h = 1, \ldots, H$: their law gives the
states $x^\tau_h$ and actions $a^\tau_h$ of the trajectories $\tau = 1, \ldots, K$ the probability

$$\prod_{\tau=1}^{K} \rho(x^\tau_1) \prod_{h=1}^{H} \mu_h(a^\tau_h \mid x^\tau_h)\,
P_h(x^\tau_{h+1} \mid x^\tau_h, a^\tau_h).$$

Then the dataset of these trajectories, with the rewards $r^\tau_h = r_h(x^\tau_h, a^\tau_h)$, is
compliant with $M$ (`IsCompliant`). Trajectories and steps are numbered from $0$: `(ω τ).1 h` is
the state $x^{\tau+1}_{h+1}$ of the outcome `ω` and `(ω τ).2 h` its action $a^{\tau+1}_{h+1}$.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.2, which notes after Assumption 2.2, without a
proof, that the assumption holds if the experimenter follows a fixed behavior policy. -/
theorem isCompliant_behaviorLaw (ρ : PMF S) (μ : Fin H → StochasticPolicy S A) (K : ℕ) :
    M.IsCompliant (M.behaviorLaw ρ μ K).toMeasure (fun τ h ω => (ω τ).1 h)
      (fun τ h ω => (ω τ).2 h) (fun τ h ω => M.reward h ((ω τ).1 h.castSucc) ((ω τ).2 h)) := by
  classical
  intro h τ B hB
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by have := τ.pos; omega⟩
  -- `κ (x, a)` is the law of the reward and the next state after `a` in `x` at stage `h`, at `B`
  obtain ⟨κ, hκ⟩ : ∃ κ : S × A → ℝ, ∀ x a, κ (x, a) =
      ((Measure.dirac (M.reward h x a)).prod (M.trans h x a).toMeasure B).toReal :=
    ⟨fun c => ((Measure.dirac (M.reward h c.1 c.2)).prod (M.trans h c.1 c.2).toMeasure B).toReal,
      fun _ _ => rfl⟩
  have hκsum : ∀ x a,
      κ (x, a) = ∑ y, (M.trans h x a y).toReal * B.indicator 1 (M.reward h x a, y) := fun x a => by
    rw [hκ, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB,
      PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun y _ =>
        ((Set.indicator_le_self _ _ y).trans_lt (PMF.apply_lt_top _ y)).ne]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (M.reward h x a, y) ∈ B <;> simp [Set.indicator, hy]
  simp only [← hκ]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Measurable.of_discrete).comap_le
    Integrable.of_finite (fun s _ _ => Integrable.of_finite.integrableOn) ?_ ?_).symm
  · rintro s ⟨C, -, rfl⟩ -
    obtain ⟨obs, hobs_def⟩ : ∃ f : (Fin (k + 1) → (Fin (H + 1) → S) × (Fin H → A)) →
        ({j : Fin (k + 1) // j ≤ τ} → S × A) × ({j : Fin (k + 1) // j < τ} → ℝ × S),
        f = stepObservations
          (fun τ h (ω : Fin (k + 1) → (Fin (H + 1) → S) × (Fin H → A)) => (ω τ).1 h)
          (fun τ h ω => (ω τ).2 h) (fun τ h ω => M.reward h ((ω τ).1 h.castSucc) ((ω τ).2 h))
          h τ := ⟨_, rfl⟩
    rw [← hobs_def]
    -- the observations depend on the trajectory `τ` only through its state and action at `h`
    have hobs : ∀ (ω : Fin k → (Fin (H + 1) → S) × (Fin H → A))
        (t : (Fin (H + 1) → S) × (Fin H → A)), obs (Fin.insertNth τ t ω) =
          obs (Fin.insertNth τ (fun _ => t.1 h.castSucc, fun _ => t.2 h) ω) := by
      intro ω t
      rw [hobs_def]
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : (j : Fin (k + 1)) = τ
        · simp only [stepObservations, hj, Fin.insertNth_apply_same]
        · simp only [stepObservations]
          rw [insertNth_apply_of_ne hj t (fun _ => t.1 h.castSucc, fun _ => t.2 h) ω]
      · simp only [stepObservations]
        rw [insertNth_apply_of_ne (ne_of_lt j.2) t (fun _ => t.1 h.castSucc, fun _ => t.2 h) ω]
    rw [← integral_indicator MeasurableSet.of_discrete,
      ← integral_indicator MeasurableSet.of_discrete, PMF.integral_eq_sum, PMF.integral_eq_sum,
      ← sub_eq_zero, ← Finset.sum_sub_distrib]
    -- the difference of the two integrands, at the trajectory in place `τ`
    obtain ⟨D, hD⟩ : ∃ D : (Fin (H + 1) → S) × (Fin H → A) → ℝ, ∀ t, D t =
        κ (t.1 h.castSucc, t.2 h) -
          B.indicator 1 (M.reward h (t.1 h.castSucc) (t.2 h), t.1 h.succ) := ⟨_, fun _ => rfl⟩
    have hw : ∀ ω : Fin (k + 1) → (Fin (H + 1) → S) × (Fin H → A),
        ((M.behaviorLaw ρ μ (k + 1)) ω).toReal = ∏ j, M.trajectoryWeight ρ μ (ω j) := fun ω => by
      simp only [behaviorLaw, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal
        (Finset.prod_nonneg fun j _ => M.trajectoryWeight_nonneg ρ μ (ω j))
    calc
      _ = ∑ ω : Fin (k + 1) → (Fin (H + 1) → S) × (Fin H → A),
          (∏ j, M.trajectoryWeight ρ μ (ω j)) * (C.indicator 1 (obs ω) * D (ω τ)) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hw, hD, ← smul_sub, smul_eq_mul]
        by_cases hω : obs ω ∈ C <;> simp [Set.indicator, hω]
      _ = 0 := by
        rw [← (Fin.insertNthEquiv (fun _ => (Fin (H + 1) → S) × (Fin H → A)) τ).sum_comp,
          Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_eq_zero fun ω _ => ?_
        -- the indicator of the observations, given the state and the action of the trajectory `τ`
        -- at the step `h`
        obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → A → ℝ, ∀ x a,
            Φ x a = C.indicator 1 (obs (Fin.insertNth τ (fun _ => x, fun _ => a) ω)) :=
          ⟨_, fun _ _ => rfl⟩
        have hG : ∀ x a, ∑ y, (μ h).prob x a * (M.trans h x a y).toReal *
            (Φ x a * (κ (x, a) - B.indicator 1 (M.reward h x a, y))) = 0 := fun x a => by
          have hP : ∑ y, (M.trans h x a y).toReal = 1 := (isRowStochastic_ofPMF (M.trans h x)).2 a
          calc
            _ = (μ h).prob x a * Φ x a * (κ (x, a) * ∑ y, (M.trans h x a y).toReal -
                ∑ y, (M.trans h x a y).toReal * B.indicator 1 (M.reward h x a, y)) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
            _ = 0 := by rw [hP, ← hκsum, mul_one, sub_self, mul_zero]
        have hstep := sum_chainWeight_step
          (fun h x a y => (μ h).prob x a * (M.trans h x a y).toReal) (M.trajectoryKernel_sum μ)
          (fun x => (ρ x).toReal) h
          (fun x a y => Φ x a * (κ (x, a) - B.indicator 1 (M.reward h x a, y))) hG
        calc
          _ = (∏ i, M.trajectoryWeight ρ μ (ω i)) * ∑ t : (Fin (H + 1) → S) × (Fin H → A),
              (ρ (t.1 0)).toReal *
                chainWeight (fun h x a y => (μ h).prob x a * (M.trans h x a y).toReal) t *
                  (Φ (t.1 h.castSucc) (t.2 h) * (κ (t.1 h.castSucc, t.2 h) -
                    B.indicator 1 (M.reward h (t.1 h.castSucc) (t.2 h), t.1 h.succ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ τ,
              Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hobs ω t, hD, hΦ,
              ← trajectoryWeight_eq]
            ring
          _ = 0 := by rw [hstep, mul_zero]
  · have hψ : Measurable fun p : ({j : Fin (k + 1) // j ≤ τ} → S × A) ×
        ({j : Fin (k + 1) // j < τ} → ℝ × S) => κ (p.1 ⟨τ, le_rfl⟩) :=
      (Measurable.of_discrete (f := κ)).comp ((measurable_pi_apply _).comp measurable_fst)
    exact (hψ.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

end Behavior

/-! ### Uncertainty quantifiers -/

section Uncertainty

variable [Fintype S] [Fintype A] {Ω : Type*} [MeasurableSpace Ω]

-- The event `E` of an uncertainty quantifier: at every stage, state and action, the penalty
-- bounds the error of the estimated backup of the estimate at the next stage.
def uncertaintyEvent (M : CountableEpisodicMDP S A H) (V : Ω → Fin (H + 1) → S → ℝ)
    (backup Γ : Ω → Fin H → S → A → ℝ) : Set Ω :=
  {ω | ∀ h x a,
    |backup ω h x a - qValue (MDP.ofPMF (M.reward h) (M.trans h)) 1 (V ω h.succ) x a| ≤ Γ ω h x a}

/-- **Uncertainty quantifier of estimated Bellman backups in an episodic MDP.** Let $M$ be an
episodic Markov decision process with a finite set of states $S$, a finite set of actions $A$ and
horizon $H$, with rewards $r_h(x, a) \in [0, 1]$, transition probabilities $P_h(x' \mid x, a)$ and
Bellman operators $(\mathbb{B}_h f)(x, a) = r_h(x, a) + \sum_{x'} P_h(x' \mid x, a)\, f(x')$. Let
$P$ be a measure on a measurable space $\Omega$ and, for each $\omega \in \Omega$ and stage
$h = 1, \ldots, H$, let $\widehat V_{h+1}(\omega) : S \to \mathbb{R}$ be an estimate,
$(\widehat{\mathbb{B}}_h \widehat V_{h+1})(\omega) : S \times A \to \mathbb{R}$ an estimated
backup and $\Gamma_h(\omega) : S \times A \to \mathbb{R}$ a penalty, as an algorithm builds them
from the data. For $\xi \in \mathbb{R}$, the penalties form a $\xi$-uncertainty quantifier with
respect to $P$ if $\xi \in (0, 1)$ and the event

$$\mathcal{E} = \big\{\omega : |(\widehat{\mathbb{B}}_h \widehat V_{h+1})(\omega)(x, a) -
(\mathbb{B}_h \widehat V_{h+1}(\omega))(x, a)| \le \Gamma_h(\omega)(x, a)
\text{ for all } x \in S,\ a \in A,\ h = 1, \ldots, H\big\}$$

satisfies $P(\mathcal{E}) \ge 1 - \xi$. Here $P(\mathcal{E})$ is the outer measure, defined also
when $\mathcal{E}$ is not measurable. The stages are numbered from $0$: `V ω h.succ` is the
estimate at the stage after the stage `h : Fin H`.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 4.1, Definition 4.1, with $P$ the joint
distribution $P_{\mathcal D}$ of the data collecting process. -/
def IsUncertaintyQuantifier (M : CountableEpisodicMDP S A H) (P : Measure Ω) (ξ : ℝ)
    (V : Ω → Fin (H + 1) → S → ℝ) (backup Γ : Ω → Fin H → S → A → ℝ) : Prop :=
  ξ ∈ Set.Ioo 0 1 ∧ ENNReal.ofReal (1 - ξ) ≤ P (uncertaintyEvent M V backup Γ)

theorem measurableSet_uncertaintyEvent (M : CountableEpisodicMDP S A H)
    {V : Ω → Fin (H + 1) → S → ℝ} {backup Γ : Ω → Fin H → S → A → ℝ}
    (hV : ∀ h x, Measurable fun ω => V ω h x) (hB : ∀ h x a, Measurable fun ω => backup ω h x a)
    (hΓ : ∀ h x a, Measurable fun ω => Γ ω h x a) :
    MeasurableSet (uncertaintyEvent M V backup Γ) := by
  simp only [uncertaintyEvent, Set.ofPred_forall]
  refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun x => MeasurableSet.iInter fun a =>
    measurableSet_le (continuous_abs.measurable.comp ((hB h x a).sub ?_)) (hΓ h x a)
  simp only [qValue]
  exact measurable_const.add (measurable_const.mul
    (Finset.measurable_sum _ fun s' _ => measurable_const.mul (hV h.succ s')))

end Uncertainty

end CountableEpisodicMDP

/-! ### Pessimistic value iteration -/

section Algorithm

variable [Fintype A]

/-- **Run of pessimistic value iteration.** Let $S$ be a set of states and $A$ a finite set of
actions, either of which may be empty, and let $H \in \mathbb{N}$ be a horizon, $H = 0$ included.
For each stage $h = 1, \ldots, H$, let $\widehat{\mathbb{B}}_h$ send every function
$f : S \to \mathbb{R}$ to an estimated Bellman backup
$\widehat{\mathbb{B}}_h f : S \times A \to \mathbb{R}$ and $\Gamma_h$ send it to a penalty
$\Gamma_h(f) : S \times A \to \mathbb{R}$, both built from the dataset $\mathcal{D}$, which enters
only through them; a penalty built from the dataset alone is a constant map. Functions
$\widehat V_h : S \to \mathbb{R}$ for $h = 1, \ldots, H + 1$, functions
$\widehat Q_h : S \times A \to \mathbb{R}$ and stochastic policies $\hat\pi_h$ for
$h = 1, \ldots, H$ form a run of pessimistic value iteration if $\widehat V_{H+1} = 0$ and, for
$h = H, H - 1, \ldots, 1$, with
$\overline Q_h = \widehat{\mathbb{B}}_h \widehat V_{h+1} - \Gamma_h(\widehat V_{h+1})$:
$\widehat Q_h(x, a) = \min\{\overline Q_h(x, a), H - h + 1\}^+$, where $y^+ = \max(y, 0)$; at
every state $x$, the distribution $\hat\pi_h(\cdot \mid x)$ maximizes
$\langle \widehat Q_h(x, \cdot), \pi_h(\cdot \mid x) \rangle_A
= \sum_{a \in A} \pi_h(a \mid x)\, \widehat Q_h(x, a)$ over all stochastic policies $\pi_h$; and
$\widehat V_h(x) = \langle \widehat Q_h(x, \cdot), \hat\pi_h(\cdot \mid x) \rangle_A$. The output
of the run is $\mathrm{Pess}(\mathcal{D}) = (\hat\pi_h)_{h=1}^{H}$. When $S$ is nonempty, $A$ is
empty and $H \ge 1$, there is no stochastic policy, so there is no run.

In Lean the stages are numbered from $0$: the stage `h : Fin H` is the stage $h + 1$, whose cap
$H - (h + 1) + 1$ is $H - h$, and `Fin.last H` is the stage $H + 1$.

Source claims: Jin, Yang and Wang write: "We consider a meta-algorithm, namely PEVI, which
constructs an estimated Bellman operator $\widehat{\mathbb{B}}_h$ based on the dataset
$\mathcal{D}$ so that
$\widehat{\mathbb{B}}_h \widehat V_{h+1} : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$
approximates $\mathbb{B}_h \widehat V_{h+1} : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$. Here
$\widehat V_{h+1} : \mathcal{S} \to \mathbb{R}$ is an estimated value function constructed by the
meta-algorithm based on $\mathcal{D}$. Note that such a construction of $\widehat{\mathbb{B}}_h$ can
be implicit in the sense that the meta-algorithm only relies on
$\widehat{\mathbb{B}}_h \widehat V_{h+1}$ instead of $\widehat{\mathbb{B}}_h$ itself." (Section 4.1,
p. 9), for an episodic Markov decision process: "We consider an episodic MDP
$(\mathcal{S}, \mathcal{A}, H, \mathcal{P}, r)$ with the state space $\mathcal{S}$, action space
$\mathcal{A}$, horizon $H$, transition kernel $\mathcal{P} = \{\mathcal{P}_h\}_{h=1}^H$, and reward
function $r = \{r_h\}_{h=1}^H$. We assume the reward function is bounded, that is,
$r_h \in [0, 1]$ for all $h \in [H]$." (Section 2.1, p. 4). Of the penalty they write: "Such a
penalty function simply flips the sign of the bonus function for promoting exploration in online
RL, which makes it easily implementable and compatible with general function approximators."
(Abstract, p. 1). The source states this without proof.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 4.1, Algorithm 1 (PEVI), which constructs
$\widehat{\mathbb{B}}_h \widehat V_{h+1}$ and $\Gamma_h$ from the dataset of an episodic Markov
decision process with rewards in $[0, 1]$ (Section 2.1) at each step. -/
structure IsPessimisticValueIteration (est pen : Fin H → (S → ℝ) → S → A → ℝ)
    (V : Fin (H + 1) → S → ℝ) (Q : Fin H → S → A → ℝ) (π : Fin H → StochasticPolicy S A) :
    Prop where
  /-- The estimate after the last stage is `0`. -/
  value_last : ∀ x, V (Fin.last H) x = 0
  /-- `Q h` is the penalized estimated backup of `V h.succ`, truncated to `[0, H - h]`. -/
  qfun_eq : ∀ h x a,
    Q h x a = max (min (est h (V h.succ) x a - pen h (V h.succ) x a) ((H : ℝ) - (h : ℕ))) 0
  /-- At every state, `π h` maximizes the average of `Q h` over stochastic policies. -/
  expect_le : ∀ h x (π' : StochasticPolicy S A),
    π'.expect (fun p => Q h p.1 p.2) x ≤ (π h).expect (fun p => Q h p.1 p.2) x
  /-- `V h.castSucc` is the average of `Q h` under `π h`. -/
  value_castSucc : ∀ h x, V h.castSucc x = (π h).expect (fun p => Q h p.1 p.2) x

/-- **Point masses on maximizing actions give a run of pessimistic value iteration.** Let $S$ be a
set of states, $A$ a finite nonempty set of actions and $H \in \mathbb{N}$, and for each stage
$h = 1, \ldots, H$ let $\widehat{\mathbb{B}}_h$ and $\Gamma_h$ send every function
$f : S \to \mathbb{R}$ to an estimated backup and a penalty $S \times A \to \mathbb{R}$, as in a
run of pessimistic value iteration (`IsPessimisticValueIteration`). Then there are estimates
$\widehat V_h$, functions $\widehat Q_h$ and actions $g_h(x) \in A$ maximizing
$\widehat Q_h(x, \cdot)$, so that $\widehat Q_h(x, b) \le \widehat Q_h(x, g_h(x))$ for every stage
$h$, state $x$ and action $b$, such that $\widehat V$, $\widehat Q$ and the policies whose
$\hat\pi_h(\cdot \mid x)$ is the point mass at $g_h(x)$ form a run of pessimistic value iteration.
So the maximization in the algorithm has a solution at every stage and state, a point mass on an
action maximizing $\widehat Q_h(x, \cdot)$, and the algorithm is defined.

Source: Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021,
PMLR 139:5084–5096; arXiv:2012.15085v3, Section 4.1, Algorithm 1, which writes the maximization
without discussing whether it has a solution; no source read here states this result. -/
theorem exists_isPessimisticValueIteration [Nonempty A]
    (est pen : Fin H → (S → ℝ) → S → A → ℝ) :
    ∃ (V : Fin (H + 1) → S → ℝ) (Q : Fin H → S → A → ℝ) (g : Fin H → S → A),
      (∀ h x b, Q h x b ≤ Q h x (g h x)) ∧
      IsPessimisticValueIteration est pen V Q fun h => ofDet (g h) := by
  classical
  let T : Fin H → (S → ℝ) → S → A → ℝ := fun h W x a =>
    max (min (est h W x a - pen h W x a) ((H : ℝ) - (h : ℕ))) 0
  let V : Fin (H + 1) → S → ℝ := Fin.reverseInduction (motive := fun _ => S → ℝ) (fun _ => 0)
    fun h W x => Finset.univ.sup' Finset.univ_nonempty (T h W x)
  have hV : ∀ h x, V h.castSucc x = Finset.univ.sup' Finset.univ_nonempty (T h (V h.succ) x) :=
    fun h x => by simp [V]
  have hg : ∀ h x, ∃ b, Finset.univ.sup' Finset.univ_nonempty (T h (V h.succ) x) =
      T h (V h.succ) x b := fun h x => by
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (T h (V h.succ) x)
    exact ⟨b, hb⟩
  choose g hg using hg
  have hmax : ∀ h x b, T h (V h.succ) x b ≤ T h (V h.succ) x (g h x) := fun h x b =>
    (hg h x) ▸ Finset.le_sup' _ (Finset.mem_univ b)
  refine ⟨V, fun h => T h (V h.succ), g, hmax, fun x => by simp [V], fun h x a => rfl,
    fun h x π' => ?_, fun h x => ?_⟩
  · rw [expect_ofDet]
    exact π'.expect_le_of_forall_le fun b => hmax h x b
  · rw [expect_ofDet, hV, hg]

end Algorithm

end Cslib.Algorithms.Lean.MarkovDecision
