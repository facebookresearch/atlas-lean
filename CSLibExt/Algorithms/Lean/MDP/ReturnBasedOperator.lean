/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.CausalTrace
public import CSLibExt.Algorithms.Lean.MDP.ImportanceSamplingEstimators
public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Return-based off-policy operators

The return-based operators of Munos, Stepleton, Harutyunyan and Bellemare (2016): for a target
policy `π`, a behaviour policy `μ` and a causal trace `c`,
`𝓡Q(x, a) = Q(x, a) + ∑_{t ≥ 0} γ^t 𝔼^μ_{x,a}[(∏_{s=1}^t c_s) δ_t]`, with the temporal
differences `δ_t = r_t + γ (𝔼_π Q)(x_{t+1}) - Q(x_t, a_t)`, the expectation at time `t` being over
the law of the trajectories `(x_0, a_0, …, x_{t+1})` from `x_0 = x` with the forced first action
`a_0 = a` and `a_s ∼ μ(· | x_s)` for `s ≥ 1`.

## Main definitions

* `HistoryPolicy.forcedFirst μ a`: the history-dependent policy that takes `a` at the initial
  state and then draws its actions from `μ`.
* `CausalTrace.massTerm`, `CausalTrace.traceMass`, `CausalTrace.HasFiniteMass`: the expectations
  `𝔼^μ_{x,a}[∏_{s=1}^t c_s]`, the expected discounted trace mass `C(x, a)` and its finiteness.
* `CausalTrace.returnOperator`: the return-based operator `𝓡`.
* `CausalTrace.constant`: the constant trace `c = λ`.

## Main statements

* `CausalTrace.summable_abs_tdTerm`: with a finite trace mass, the series of `𝓡` converges
  absolutely.
* `CausalTrace.returnOperator_affine`: `Q ↦ 𝓡Q` is affine.
* `CausalTrace.pow_mul_tdTerm_constant`: without a bound on the trace mass the series can diverge.

## References

* R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
  Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016),
  arXiv:1606.02647v2, Section 2.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

open Simplex

namespace HistoryPolicy

variable {S A : Type u}

-- The history-dependent policy that takes the action `a` at the initial state and then, after a
-- history of length `t ≥ 1` ending in the state `x_t`, draws its action from `μ(· | x_t)`. Every
-- action is available.
@[nolint docBlame]
noncomputable def forcedFirst [Fintype A] (μ : StochasticPolicy S A) (a : A) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := match t, h with
    | 0, _ => PMF.pure a
    | t + 1, h => μ.toHistoryPolicy.actionLaw (t + 1) h
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

theorem forcedFirst_actionLaw_zero_self [Fintype A] (μ : StochasticPolicy S A) (a : A)
    (h : History S A 0) : ((forcedFirst μ a).actionLaw 0 h a).toReal = 1 := by
  change (PMF.pure a a).toReal = 1
  rw [PMF.pure_apply_self, ENNReal.toReal_one]

theorem forcedFirst_actionLaw_zero_of_ne [Fintype A] (μ : StochasticPolicy S A) (a : A)
    (h : History S A 0) {b : A} (hb : b ≠ a) : ((forcedFirst μ a).actionLaw 0 h b).toReal = 0 := by
  change (PMF.pure a b).toReal = 0
  rw [PMF.pure_apply_of_ne _ _ hb, ENNReal.toReal_zero]

theorem forcedFirst_actionLaw_succ [Fintype A] (μ : StochasticPolicy S A) (a : A) (t : ℕ)
    (h : History S A (t + 1)) (b : A) :
    ((forcedFirst μ a).actionLaw (t + 1) h b).toReal = μ.prob (History.last (t + 1) h) b :=
  StochasticPolicy.toHistoryPolicy_actionLaw_toReal μ (t + 1) h b

variable [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}

-- The law of the histories of length `0` from `x` is the Dirac mass at `x`.
theorem law_zero_toReal_apply (M : MDP S A ℝ) (hM : M.Stochastic) (p : HistoryPolicy available)
    (x s : S) : (law M hM p x 0 s).toReal = if s = x then 1 else 0 := by
  rw [law_toReal_apply]
  simp only [weight, factors, History.origin, List.prod_nil, mul_one]
  by_cases hs : s = x <;> simp [hs]

-- The real masses of the law of the histories of length `t` sum to `1`.
private theorem sum_law_toReal_eq_one (M : MDP S A ℝ) (hM : M.Stochastic)
    (p : HistoryPolicy available) (x : S) (t : ℕ) :
    ∑ h : History S A t, (law M hM p x t h).toReal = 1 := by
  have hmass := (isRowStochastic_ofPMF (fun _ : Unit => law M hM p x t)).2 ()
  exact hmass

-- With the forced first action, integrating at time `1`.
theorem sum_law_one_forcedFirst (M : MDP S A ℝ) (hM : M.Stochastic) (μ : StochasticPolicy S A)
    (x : S) (a : A) (F : History S A 0 → A → S → ℝ) :
    ∑ q : History S A 0 × (A × S), (law M hM (forcedFirst μ a) x (0 + 1) q).toReal *
        F q.1 q.2.1 q.2.2 = ∑ y, M.prob x a y * F x a y := by
  rw [sum_law_succ_mul M hM (forcedFirst μ a) x 0 F]
  change ∑ h : S, _ = _
  rw [Finset.sum_eq_single x (fun s _ hs => by rw [law_zero_toReal_apply]; simp [hs])
    (by simp), law_zero_toReal_apply]
  simp only [ite_true, one_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [forcedFirst_actionLaw_zero_of_ne μ a _ hb, zero_mul]) (by simp),
    forcedFirst_actionLaw_zero_self, one_mul]
  rfl

-- With the forced first action, integrating at a time `t + 1 ≥ 1`: the action is drawn from `μ`.
theorem sum_law_succ_forcedFirst (M : MDP S A ℝ) (hM : M.Stochastic) (μ : StochasticPolicy S A)
    (x : S) (a : A) (t : ℕ) (F : History S A (t + 1) → A → S → ℝ) :
    ∑ q : History S A (t + 1) × (A × S), (law M hM (forcedFirst μ a) x (t + 1 + 1) q).toReal *
        F q.1 q.2.1 q.2.2 =
      ∑ h : History S A (t + 1), (law M hM (forcedFirst μ a) x (t + 1) h).toReal *
        ∑ b, μ.prob (History.last (t + 1) h) b *
          ∑ y, M.prob (History.last (t + 1) h) b y * F h b y := by
  rw [sum_law_succ_mul M hM (forcedFirst μ a) x (t + 1) F]
  simp only [forcedFirst_actionLaw_succ]

end HistoryPolicy

namespace Simplex.CausalTrace

variable {X A : Type u} [Fintype X] [Fintype A] [DecidableEq X]

/-! ### The trace mass and the operator -/

-- The expectation `𝔼^μ_{x,a}[∏_{s=1}^t c_s]` of the product of the trace along the trajectory
-- `(x_0, a_0, …, x_t, a_t)`, under the law of the trajectories from `x_0 = x` with the forced first
-- action `a_0 = a` and `a_s ∼ μ(· | x_s)` for `s ≥ 1`: a finite sum over the histories of
-- `t + 1` transitions.
@[nolint docBlame]
noncomputable def massTerm (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic)
    (μ : StochasticPolicy X A) (x : X) (a : A) (t : ℕ) : ℝ :=
  ∑ q : History X A t × (A × X),
    (HistoryPolicy.law M hM (HistoryPolicy.forcedFirst μ a) x (t + 1) q).toReal *
      c.traceProd t q.1 q.2.1

-- The expected discounted trace mass `C(x, a) = ∑_{t ≥ 0} γ^t 𝔼^μ_{x,a}[∏_{s=1}^t c_s]`, the sum of
-- the series, which is its value when the series converges (`HasFiniteMass`).
@[nolint docBlame]
noncomputable def traceMass (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (μ : StochasticPolicy X A) (x : X) (a : A) : ℝ :=
  ∑' t : ℕ, γ ^ t * c.massTerm M hM μ x a t

-- The expected discounted trace mass is finite at every pair: its series converges absolutely.
@[nolint docBlame]
def HasFiniteMass (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (μ : StochasticPolicy X A) : Prop :=
  ∀ x a, Summable fun t : ℕ => γ ^ t * c.massTerm M hM μ x a t

-- The `t`-th expectation `𝔼^μ_{x,a}[(∏_{s=1}^t c_s) δ_t]` of the operator, with
-- `δ_t = r_t + γ (𝔼_π Q)(x_{t+1}) - Q(x_t, a_t)`.
@[nolint docBlame]
noncomputable def tdTerm (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (π μ : StochasticPolicy X A) (Q : X × A → ℝ) (x : X) (a : A) (t : ℕ) : ℝ :=
  ∑ q : History X A t × (A × X),
    (HistoryPolicy.law M hM (HistoryPolicy.forcedFirst μ a) x (t + 1) q).toReal *
      (c.traceProd t q.1 q.2.1 * (M.reward (History.last t q.1) q.2.1 +
        γ * π.expect Q q.2.2 - Q (History.last t q.1, q.2.1)))

/-- **Return-based off-policy operator.** Let $M$ be a Markov decision process with a finite set of
states $X$, a finite set of actions $A$, real rewards $r(x, a)$ and transition probabilities
$P(x' \mid x, a)$ that are nonnegative and sum to $1$ over $x'$, and let $\gamma$ be a real number.
Let $\pi$ and $\mu$ be stochastic policies. For a pair $(x, a)$, let $\mathbb{P}^\mu_{x,a}$ denote
the trajectory law, on histories of every length, of the history-dependent policy that takes the
action $a$ at the initial state $x_0 = x$ and draws $a_t \sim \mu(\cdot \mid x_t)$ for $t \ge 1$;
the initial action is forced even when $\mu(a \mid x) = 0$. Write $\mathbb{E}^\mu_{x,a}$ for its
expectations, $r_t = r(x_t, a_t)$ and $(\mathbb{E}_\pi Q)(y) = \sum_b \pi(b \mid y) Q(y, b)$. For a
causal trace $c$ the expected discounted trace mass at $(x, a)$ is

$$C(x, a) = \sum_{t \ge 0} \gamma^t\, \mathbb{E}^\mu_{x,a}\Bigl[\prod_{s=1}^t c_s\Bigr].$$

When the series $C(x, a)$ converges absolutely for every pair, the return-based operator sends a
Q-function $Q$ to

$$
\mathcal{R}Q(x, a) = Q(x, a) + \sum_{t \ge 0} \gamma^t\,
  \mathbb{E}^\mu_{x,a}\Bigl[\Bigl(\prod_{s=1}^t c_s\Bigr) \delta_t\Bigr], \qquad
  \delta_t = r_t + \gamma\, (\mathbb{E}_\pi Q)(x_{t+1}) - Q(x_t, a_t),
$$

where the $t$-th expectation is over the histories $(x_0, a_0, \dots, x_t, a_t, x_{t+1})$ of
length $t + 1$.

In Lean the law is `HistoryPolicy.law M hM (HistoryPolicy.forcedFirst μ a) x`, for
`hM : M.Stochastic`, and the histories of length $t + 1$ are the triples $(h_t, a_t, x_{t+1})$ of
`History X A t × (A × X)`. The $t$-th expectations are `massTerm` and `tdTerm`, the trace mass is
`traceMass`, the absolute convergence of its series at every pair is `HasFiniteMass`, a hypothesis
of the operator that the `tsum` itself does not need (a divergent `tsum` is $0$): it is kept,
unused, because the definition makes the finiteness of $C$ part of it; the products
$\prod_{s=1}^t c_s$ are `CausalTrace.traceProd`, and the sums are `tsum`s. The sets of states and
actions need not be nonempty.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 2, equation (3) (p. 3), for the
definition of the operator. The source takes $\gamma \in [0, 1)$ (p. 2) and defines $\mathcal{R}$
for arbitrary non-negative coefficients, with a single expectation $\mathbb{E}_\mu$ of the whole
series over the infinite trajectory; here $\gamma$ is any real number, each time contributes an
expectation computed as a finite sum, and the convergence of the trace mass is part of the
definition. -/
noncomputable def returnOperator (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic)
    (γ : ℝ) (π μ : StochasticPolicy X A) (_hc : c.HasFiniteMass M hM γ μ) (Q : X × A → ℝ) :
    X × A → ℝ :=
  fun p => Q p + ∑' t : ℕ, γ ^ t * c.tdTerm M hM γ π μ Q p.1 p.2 t

theorem returnOperator_apply (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (π μ : StochasticPolicy X A) (hc : c.HasFiniteMass M hM γ μ) (Q : X × A → ℝ) (x : X)
    (a : A) : c.returnOperator M hM γ π μ hc Q (x, a) =
      Q (x, a) + ∑' t : ℕ, γ ^ t * c.tdTerm M hM γ π μ Q x a t :=
  rfl

/-! ### Bounds -/

-- A weighted finite sum with nonnegative weights: `|∑ ℓ W g| ≤ B ∑ ℓ W` when `|g| ≤ B`.
private theorem abs_sum_mul_le {ι : Type*} (s : Finset ι) (ℓ W g : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hW : ∀ i, 0 ≤ W i) {B : ℝ} (hg : ∀ i, |g i| ≤ B) :
    |∑ i ∈ s, ℓ i * (W i * g i)| ≤ B * ∑ i ∈ s, ℓ i * W i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hℓ i), abs_of_nonneg (hW i)]
  have := mul_le_mul_of_nonneg_left (hg i) (mul_nonneg (hℓ i) (hW i))
  linarith

theorem massTerm_nonneg (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic)
    (μ : StochasticPolicy X A) (x : X) (a : A) (t : ℕ) : 0 ≤ c.massTerm M hM μ x a t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (c.traceProd_nonneg _ _ _)

-- The `t`-th expectation of the operator is at most `B` times the `t`-th trace mass when the
-- temporal differences are at most `B` in absolute value.
theorem abs_tdTerm_le (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (π μ : StochasticPolicy X A) (Q : X × A → ℝ) {B : ℝ}
    (hB : ∀ y b z, |M.reward y b + γ * π.expect Q z - Q (y, b)| ≤ B) (x : X) (a : A) (t : ℕ) :
    |c.tdTerm M hM γ π μ Q x a t| ≤ B * c.massTerm M hM μ x a t :=
  abs_sum_mul_le _ _ _ _ (fun _ => ENNReal.toReal_nonneg) (fun _ => c.traceProd_nonneg _ _ _)
    fun _ => hB _ _ _

omit [Fintype X] [DecidableEq X] in
-- The temporal differences are bounded.
theorem exists_abs_td_le [Finite X] (M : MDP X A ℝ) (γ : ℝ) (π : StochasticPolicy X A)
    (Q : X × A → ℝ) :
    ∃ B : ℝ, ∀ y b z, |M.reward y b + γ * π.expect Q z - Q (y, b)| ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : X × A × X =>
    |M.reward p.1 p.2.1 + γ * π.expect Q p.2.2 - Q (p.1, p.2.1)|).bddAbove
  exact ⟨B, fun y b z => hB ⟨(y, b, z), rfl⟩⟩

-- With a finite trace mass, the series of the operator converges absolutely.
theorem summable_abs_tdTerm (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (π μ : StochasticPolicy X A) (hc : c.HasFiniteMass M hM γ μ) (Q : X × A → ℝ) (x : X)
    (a : A) : Summable fun t : ℕ => |γ ^ t * c.tdTerm M hM γ π μ Q x a t| := by
  obtain ⟨B, hB⟩ := exists_abs_td_le M γ π Q
  refine Summable.of_nonneg_of_le (fun t => abs_nonneg _) (fun t => ?_)
    (((hc x a).abs).mul_left B)
  rw [abs_mul, abs_mul, abs_of_nonneg (c.massTerm_nonneg M hM μ x a t)]
  have := abs_tdTerm_le c M hM γ π μ Q hB x a t
  nlinarith [abs_nonneg (γ ^ t), abs_nonneg (c.tdTerm M hM γ π μ Q x a t)]

omit [Fintype X] [DecidableEq X] in
private theorem expect_affine (π : StochasticPolicy X A) (Q₁ Q₂ : X × A → ℝ) (α : ℝ) (y : X) :
    π.expect (α • Q₁ + (1 - α) • Q₂) y = α * π.expect Q₁ y + (1 - α) * π.expect Q₂ y := by
  simp only [StochasticPolicy.expect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

-- The `t`-th expectations of the operator are affine in `Q`.
theorem tdTerm_affine (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (π μ : StochasticPolicy X A) (Q₁ Q₂ : X × A → ℝ) (α : ℝ) (x : X) (a : A) (t : ℕ) :
    c.tdTerm M hM γ π μ (α • Q₁ + (1 - α) • Q₂) x a t =
      α * c.tdTerm M hM γ π μ Q₁ x a t + (1 - α) * c.tdTerm M hM γ π μ Q₂ x a t := by
  simp only [tdTerm, Finset.mul_sum, ← Finset.sum_add_distrib, expect_affine, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

-- The return-based operator is affine.
theorem returnOperator_affine (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (π μ : StochasticPolicy X A) (hc : c.HasFiniteMass M hM γ μ) (Q₁ Q₂ : X × A → ℝ) (α : ℝ) :
    c.returnOperator M hM γ π μ hc (α • Q₁ + (1 - α) • Q₂) =
      α • c.returnOperator M hM γ π μ hc Q₁ + (1 - α) • c.returnOperator M hM γ π μ hc Q₂ := by
  funext p
  have h1 := (c.summable_abs_tdTerm M hM γ π μ hc Q₁ p.1 p.2).of_abs
  have h2 := (c.summable_abs_tdTerm M hM γ π μ hc Q₂ p.1 p.2).of_abs
  simp only [returnOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tdTerm_affine]
  have : ∑' t : ℕ, γ ^ t * (α * c.tdTerm M hM γ π μ Q₁ p.1 p.2 t +
      (1 - α) * c.tdTerm M hM γ π μ Q₂ p.1 p.2 t) =
      α * ∑' t : ℕ, γ ^ t * c.tdTerm M hM γ π μ Q₁ p.1 p.2 t +
        (1 - α) * ∑' t : ℕ, γ ^ t * c.tdTerm M hM γ π μ Q₂ p.1 p.2 t := by
    rw [← h1.tsum_mul_left, ← h2.tsum_mul_left, ← (h1.mul_left α).tsum_add (h2.mul_left _)]
    exact tsum_congr fun t => by ring
  rw [this]
  ring

/-! ### Constant traces -/

omit [Fintype X] [Fintype A] [DecidableEq X] in
-- The constant trace `c = λ`, the trace of the off-policy `Q^π(λ)` operator.
@[nolint docBlame]
def constant (lam : ℝ) (hlam : 0 ≤ lam) : CausalTrace X A where
  coeff _ _ _ := lam
  coeff_nonneg _ _ _ := hlam

omit [Fintype X] [Fintype A] [DecidableEq X] in
theorem traceProd_constant (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ (t : ℕ) (h : History X A t) (b : A), (constant lam hlam).traceProd t h b = lam ^ t
  | 0, _, _ => by rw [traceProd_zero, pow_zero]
  | t + 1, h, b => by
    rw [traceProd_succ, traceProd_constant lam hlam t, pow_succ]
    rfl

theorem sum_law_forcedFirst_succ (M : MDP X A ℝ) (hM : M.Stochastic) (μ : StochasticPolicy X A)
    (x : X) (a : A) (t : ℕ) :
    ∑ q : History X A t × (A × X),
      (HistoryPolicy.law M hM (HistoryPolicy.forcedFirst μ a) x (t + 1) q).toReal = 1 :=
  HistoryPolicy.sum_law_toReal_eq_one M hM _ x (t + 1)

-- The constant trace `λ` has the trace masses `λ^t`.
theorem massTerm_constant (M : MDP X A ℝ) (hM : M.Stochastic) (μ : StochasticPolicy X A)
    (lam : ℝ) (hlam : 0 ≤ lam) (x : X) (a : A) (t : ℕ) :
    (constant lam hlam).massTerm M hM μ x a t = lam ^ t := by
  rw [massTerm]
  simp only [traceProd_constant]
  rw [← Finset.sum_mul, sum_law_forcedFirst_succ, one_mul]

-- Without a bound on the trace mass the series can diverge: with the reward `1`, `Q = 0` and
-- `γ > 0`, the constant trace `2/γ` gives the terms `2^t`.
theorem pow_mul_tdTerm_constant (M : MDP X A ℝ) (hM : M.Stochastic) (hr : ∀ y b, M.reward y b = 1)
    {γ : ℝ} (hγ : 0 < γ) (π μ : StochasticPolicy X A) (x : X) (a : A) (t : ℕ) :
    γ ^ t * (constant (2 / γ) (div_nonneg zero_le_two hγ.le)).tdTerm M hM γ π μ 0 x a t =
      2 ^ t := by
  rw [tdTerm]
  simp only [traceProd_constant, hr, Pi.zero_apply, sub_zero]
  have he : ∀ y, π.expect (0 : X × A → ℝ) y = 0 := fun y => by simp [StochasticPolicy.expect]
  simp only [he, mul_zero, add_zero, mul_one]
  rw [← Finset.sum_mul, sum_law_forcedFirst_succ, one_mul, ← mul_pow, mul_div_cancel₀ _ hγ.ne']

/-! ### The first trace masses -/

-- The trace mass at time `0` is `1`.
theorem massTerm_zero (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic)
    (μ : StochasticPolicy X A) (x : X) (a : A) : c.massTerm M hM μ x a 0 = 1 := by
  have h := HistoryPolicy.sum_law_one_forcedFirst M hM μ x a (fun h b _ => c.traceProd 0 h b)
  simp only [traceProd_zero, mul_one] at h
  rw [massTerm]
  simp only [traceProd_zero, mul_one]
  rw [h, hM.2 x a]

-- The trace mass at a time `k + 1`, integrated over the last action and next state: the trace
-- at time `k + 1` is replaced by its average under `μ`.
theorem massTerm_succ (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic)
    (μ : StochasticPolicy X A) (x : X) (a : A) (k : ℕ) :
    c.massTerm M hM μ x a (k + 1) = ∑ h : History X A k × (A × X),
      (HistoryPolicy.law M hM (HistoryPolicy.forcedFirst μ a) x (k + 1) h).toReal *
        (c.traceProd k h.1 h.2.1 * ∑ b, μ.prob h.2.2 b * c.coeff k.succPNat b h) := by
  rw [massTerm, HistoryPolicy.sum_law_succ_forcedFirst M hM μ x a k
    (fun h b _ => c.traceProd (k + 1) h b)]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, hM.2, one_mul, traceProd_succ]
  change μ.prob h.2.2 b * (c.traceProd k h.1 h.2.1 * c.coeff k.succPNat b h) = _
  ring

end Simplex.CausalTrace

end Cslib.Algorithms.Lean.MarkovDecision
