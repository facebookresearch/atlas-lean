/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyGradient
public import CSLibExt.MachineLearning.GraphicalModels.KernelCausalBayesNet
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Local surrogate of the expected return

Let `M` be a Markov decision process with a finite set of states `S`, a finite set of actions `A`,
real rewards `r(s, a)` and transition probabilities `P(s, a, s')` that are nonnegative and sum to
`1` over `s'`, let `0 ≤ γ < 1`, and let `μ : S → ℝ` be initial state weights; for a probability
vector `μ = ρ₀` they are the distribution of the initial state `s₀`. A reward `r : S → ℝ` of the
state alone is the case `r(s, a) = r(s)` for every action `a`. For a stochastic policy `π`
(`StochasticPolicy`), the return `η(π) = ∑ s₀, μ(s₀) V^π(s₀)` is `policyObjective`, and the
action value `Q^π`, the value `V^π` and the advantage `A^π = Q^π - V^π` are `stochQValue`,
`stochValue` and `advantage`. This file defines

* `visitationFrequency`: the unnormalized discounted visitation frequency
  `ρ_π(s) = (1 - γ)⁻¹ ∑ s₀, μ(s₀) d^π_{s₀}(s)` of `π`, where `d^π_{s₀}` is the normalized
  discounted state occupancy `occupancy`;
* `localSurrogate`: the local surrogate of the return of a policy `π'` around `π`,
  `L_π(π') = η(π) + ∑ s, ρ_π(s) ∑ a, π'(a | s) A^π(s, a)`;
* `maxTVDist`: the maximal total variation distance
  `D^max_TV(π, π') = ⨆ s, D_TV(π(· | s) ‖ π'(· | s))` of two stochastic policies, where
  `D_TV(p ‖ q) = ½ ∑ a, |p(a) - q(a)|` is `MathlibExt.Probability.MarkovMixing.tvDist`;
* `maxKLDiv`: the maximal Kullback–Leibler divergence
  `D^max_KL(π, π') = ⨆ s, KL(π(· | s) ‖ π'(· | s))`, a value in `[0, ∞]`, where `KL` is Mathlib's
  `klDiv` of the laws (`stdSimplexMeasure`) of the two action distributions.

A supremum over an empty set of states is `0`.

## Main results

* `hasSum_visitationFrequency`: `ρ_π(s) = ∑ₜ γᵗ ∑ s₀, μ(s₀) (P^π)ᵗ(s₀, s)`, where `P^π` is the
  transition matrix of the chain that `π` induces (`policyKernel`); for a probability vector `μ`,
  `∑ s₀, μ(s₀) (P^π)ᵗ(s₀, s)` is the probability that `sₜ = s`.
* `hasSum_policyObjective`: for a reward `r(s)` of the state alone,
  `η(π) = ∑ₜ γᵗ ∑ s, (∑ s₀, μ(s₀) (P^π)ᵗ(s₀, s)) r(s)`, the expected discounted reward
  `∑ₜ γᵗ E[r(sₜ)]` for a probability vector `μ`.
* `tvDist_eq_totalVariationDist`: for probability vectors `p` and `q` on a finite nonempty set `A`
  whose singletons are measurable, `D_TV(p ‖ q) = sup_{B ⊆ A} |p(B) - q(B)|`, the total variation
  distance `totalVariationDist` of their laws.
* `klDiv_stdSimplexMeasure`: for such `p` and `q`, `KL(p ‖ q) = ∑ a, p(a) log (p(a) / q(a))` when
  `q(a) = 0` implies `p(a) = 0`, and `KL(p ‖ q) = ∞` otherwise.
* `localSurrogate_self`: `L_π(π) = η(π)`.
* `hasFDerivAt_localSurrogate`: if the action probabilities of a family of policies `π_t`, `t` in a
  real normed space, have Fréchet derivatives at `x`, then `t ↦ η(π_t)` is differentiable at `x`
  and `t ↦ L_{π_x}(π_t)` has the same derivative there: the surrogate matches the return to first
  order.

## Other results

* `sum_visitationFrequency_mul` and `policyObjective_eq_sum_visitationFrequency_mul`: averages
  against `ρ_π` are discounted sums along the chain, and `η(π) = ∑ s, ρ_π(s) r^π(s)` with the
  one-step reward `r^π(s) = ∑ a, π(a | s) r(s, a)` (`policyReward`).
* `policyObjective_eq_add_sum_visitationFrequency`: the performance difference lemma
  `η(π') = η(π) + ∑ s, ρ_{π'}(s) ∑ a, π'(a | s) A^π(s, a)`, from
  `performance_difference_initial`; the surrogate replaces `ρ_{π'}` by `ρ_π`.
* `tvDist_le_maxTVDist`, `exists_maxTVDist_eq`, `klDiv_le_maxKLDiv` and `exists_maxKLDiv_eq`: over
  a finite nonempty set of states the two suprema are maxima.

## References

* J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
  Optimization*, arXiv:1502.05477v5, Section 2 (the MDP with a state reward, `η`, `Q^π`, `V^π`,
  `A^π`, `ρ_π`, equations (1) to (4)) and Section 3 (`D_TV`, `D^max_TV` as equation (7), and
  `D^max_KL`). The original publication, in the Proceedings of the 32nd International Conference
  on Machine Learning (ICML 2015), PMLR 37, states the same notions for a cost to be minimized.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix Filter Topology MeasureTheory InformationTheory StochasticPolicy
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)
open Cslib.MachineLearning.GraphicalModels (stdSimplexMeasure stdSimplexMeasure_singleton)
open scoped ENNReal

variable {S A : Type*}

/-! ### The visitation frequency and the surrogate -/

section Surrogate

variable [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-- **Unnormalized discounted visitation frequency of a stochastic policy.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, let $\mu : S \to \mathbb{R}$ be initial state weights and let $\pi$ be a
stochastic policy. The unnormalized discounted visitation frequency of $\pi$ from $\mu$ at a state
$s$ is

$$\rho_\pi(s) = (1-\gamma)^{-1} \sum_{s_0 \in S} \mu(s_0)\, d^\pi_{s_0}(s),$$

where $d^\pi_{s_0}(s) = (1-\gamma) \sum_{t \ge 0} \gamma^t \Pr^\pi(s_t = s \mid s_0)$ is the
normalized discounted state occupancy of $\pi$ from $s_0$ (`occupancy`).

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 2, which writes the unnormalized discounted visitation
frequencies as $\rho_\pi(s) = P(s_0 = s) + \gamma P(s_1 = s) + \gamma^2 P(s_2 = s) + \cdots$
for $s_0 \sim \rho_0$ and actions chosen by $\pi$. -/
noncomputable def visitationFrequency (μ : S → ℝ) (π : StochasticPolicy S A) (s : S) : ℝ :=
  (1 - γ)⁻¹ * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 π s₀ s

/-- **Local surrogate of the discounted return around a stochastic policy.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
let $0 \le \gamma < 1$ and let $\mu : S \to \mathbb{R}$ be initial state weights. For stochastic
policies $\pi$ and $\tilde\pi$, the local surrogate of the return of $\tilde\pi$ around
$\pi$ is

$$L_\pi(\tilde\pi) = \eta(\pi) + \sum_{s \in S} \rho_\pi(s) \sum_{a \in A} \tilde\pi(a \mid s)\,
A_\pi(s, a),$$

where $\eta(\pi) = \sum_{s_0 \in S} \mu(s_0) V_\pi(s_0)$ is the return of $\pi$
(`policyObjective`), $V_\pi$ its value (`stochValue`), $A_\pi = Q_\pi - V_\pi$ its advantage
(`advantage`) and $\rho_\pi$ its unnormalized discounted visitation frequency from $\mu$
(`visitationFrequency`). A reward $r(s)$ of the state alone is the case $r(s, a) = r(s)$ for every
action $a$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 2, equation (3), for a reward $r(s)$ of the state
alone and an initial distribution $\rho_0$. -/
noncomputable def localSurrogate (μ : S → ℝ) (π π' : StochasticPolicy S A) : ℝ :=
  policyObjective hM hγ0 hγ1 μ π +
    ∑ s, visitationFrequency hM hγ0 hγ1 μ π s * ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a

include hM hγ0 hγ1

-- Averages against `ρ_π` are discounted sums along the chain:
-- `∑ s, ρ_π(s) f(s) = ∑ s₀, μ(s₀) V_f(s₀)`, where `V_f` is the value of the reward `f` in the
-- chain `P^π`.
theorem sum_visitationFrequency_mul (μ : S → ℝ) (π : StochasticPolicy S A) (f : S → ℝ) :
    ∑ s, visitationFrequency hM hγ0 hγ1 μ π s * f s =
      ∑ s₀, μ s₀ * mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 f s₀ := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  have key : ∀ s₀, ∑ s, occupancy hM hγ0 hγ1 π s₀ s * f s =
      (1 - γ) * mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 f s₀ :=
    fun s₀ => sum_visitation_mul (policyKernel_mem hM π) hγ0 hγ1 f s₀
  calc ∑ s, visitationFrequency hM hγ0 hγ1 μ π s * f s
      = ∑ s₀, μ s₀ * ((1 - γ)⁻¹ * ∑ s, occupancy hM hγ0 hγ1 π s₀ s * f s) := by
        simp only [visitationFrequency, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun s₀ _ => ?_
        rw [key, inv_mul_cancel_left₀ h1]

-- The return is the average of the one-step reward `r^π` against `ρ_π`.
theorem policyObjective_eq_sum_visitationFrequency_mul (μ : S → ℝ) (π : StochasticPolicy S A) :
    policyObjective hM hγ0 hγ1 μ π =
      ∑ s, visitationFrequency hM hγ0 hγ1 μ π s * policyReward M π s :=
  (sum_visitationFrequency_mul hM hγ0 hγ1 μ π (policyReward M π)).symm

/-- **Discounted visitation frequency of a stochastic policy as a series.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, let $\mu : S \to \mathbb{R}$ be initial state weights, let $\pi$ be a
stochastic policy and let $P^\pi(s, s') = \sum_a \pi(a \mid s) P(s, a, s')$ be the transition
matrix of the chain it induces (`policyKernel`). Then for every state $s$ the series
$\sum_{t \ge 0} \gamma^t \sum_{s_0 \in S} \mu(s_0) (P^\pi)^t(s_0, s)$ is absolutely convergent and
its sum is the unnormalized discounted visitation frequency $\rho_\pi(s)$
(`visitationFrequency`). For a probability vector $\mu$, $\sum_{s_0} \mu(s_0) (P^\pi)^t(s_0, s)$ is
the probability that $s_t = s$ in the chain $P^\pi$ started from the law $\mu$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 2, which defines
$\rho_\pi(s) = P(s_0 = s) + \gamma P(s_1 = s) + \gamma^2 P(s_2 = s) + \cdots$ for
$s_0 \sim \rho_0$. -/
theorem hasSum_visitationFrequency (μ : S → ℝ) (π : StochasticPolicy S A) (s : S) :
    HasSum (fun t => γ ^ t * ∑ s₀, μ s₀ * (policyKernel M π ^ t) s₀ s)
      (visitationFrequency hM hγ0 hγ1 μ π s) := by
  have hP := policyKernel_mem hM π
  have h1 : (1 - γ) ≠ 0 := by linarith
  have hsum : Summable fun t => γ ^ t * ∑ s₀, μ s₀ * (policyKernel M π ^ t) s₀ s := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right
      (∑ s₀, |μ s₀|)) fun t => ?_
    have hPt := pow_mem hP t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun s₀ _ => ?_)) (pow_nonneg hγ0 t)
    rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hPt)]
    exact mul_le_of_le_one_right (abs_nonneg _) (le_one_of_mem_rowStochastic hPt)
  rw [hsum.hasSum_iff_tendsto_nat]
  have h := (tendsto_finsetSum Finset.univ fun s₀ _ =>
    (tendsto_visitation hP hγ0 hγ1 s₀ s).const_mul (μ s₀)).const_mul (1 - γ)⁻¹
  refine h.congr fun n => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s₀ _ => ?_
  field_simp

/-- **Return of a stochastic policy as a discounted series of state rewards.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, a real
reward $r(s)$ of the state alone (the reward of every action $a$ in $s$ is $r(s)$) and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$,
let $\mu : S \to \mathbb{R}$ be initial state weights, let $\pi$ be a stochastic policy and let
$P^\pi(s, s') = \sum_a \pi(a \mid s) P(s, a, s')$ be the transition matrix of the chain it induces
(`policyKernel`). Then the series
$\sum_{t \ge 0} \gamma^t \sum_{s \in S} \bigl(\sum_{s_0 \in S} \mu(s_0) (P^\pi)^t(s_0, s)\bigr)
r(s)$ is absolutely convergent and its sum is the return
$\eta(\pi) = \sum_{s_0} \mu(s_0) V_\pi(s_0)$ (`policyObjective`). For a probability vector $\mu$,
the term of index $t$ is $\gamma^t$ times the expected reward $\mathbb{E}[r(s_t)]$ in the chain
$P^\pi$ started from the law $\mu$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 2, which defines
$\eta(\pi) = \mathbb{E}\bigl[\sum_{t \ge 0} \gamma^t r(s_t)\bigr]$ for $s_0 \sim \rho_0$,
$a_t \sim \pi(\cdot \mid s_t)$ and $s_{t+1} \sim P(\cdot \mid s_t, a_t)$. -/
theorem hasSum_policyObjective {r : S → ℝ} (hr : ∀ s a, M.reward s a = r s) (μ : S → ℝ)
    (π : StochasticPolicy S A) :
    HasSum (fun t => γ ^ t * ∑ s, (∑ s₀, μ s₀ * (policyKernel M π ^ t) s₀ s) * r s)
      (policyObjective hM hγ0 hγ1 μ π) := by
  have hrew : policyReward M π = r := funext fun s => by
    simp only [policyReward, hr, ← Finset.sum_mul, π.sum_prob, one_mul]
  rw [policyObjective_eq_sum_visitationFrequency_mul hM hγ0 hγ1, hrew]
  refine (hasSum_sum fun s _ =>
    (hasSum_visitationFrequency hM hγ0 hγ1 μ π s).mul_right (r s)).congr_fun fun t => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **The local surrogate around a stochastic policy is exact at that policy.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$ and let $\mu : S \to \mathbb{R}$ be initial state weights. For every stochastic
policy $\pi$, the local surrogate (`localSurrogate`) of the return of $\pi$ around $\pi$ is its
return, $L_\pi(\pi) = \eta(\pi)$, since $\sum_a \pi(a \mid s) A_\pi(s, a) = 0$ for every state
$s$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 2, which states
$L_{\pi_{\theta_0}}(\pi_{\theta_0}) = \eta(\pi_{\theta_0})$ for a parametrized policy. -/
theorem localSurrogate_self (μ : S → ℝ) (π : StochasticPolicy S A) :
    localSurrogate hM hγ0 hγ1 μ π π = policyObjective hM hγ0 hγ1 μ π := by
  simp [localSurrogate, sum_prob_mul_advantage hM hγ0 hγ1 π]

-- The performance difference lemma with the visitation frequency (TRPO, equation (2)):
-- `η(π') = η(π) + ∑ s, ρ_{π'}(s) ∑ a, π'(a | s) A^π(s, a)`; the surrogate `L_π(π')` is the same
-- expression with `ρ_π` in place of `ρ_{π'}`.
theorem policyObjective_eq_add_sum_visitationFrequency (μ : S → ℝ)
    (π π' : StochasticPolicy S A) :
    policyObjective hM hγ0 hγ1 μ π' = policyObjective hM hγ0 hγ1 μ π +
      ∑ s, visitationFrequency hM hγ0 hγ1 μ π' s *
        ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a := by
  rw [← sub_eq_iff_eq_add']
  simp only [policyObjective, visitationFrequency]
  rw [performance_difference_initial hM hγ0 hγ1 π π' μ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The local surrogate matches the return of a stochastic policy to first order.** Let $M$ be a
Markov decision process with a finite set of states $S$, a finite set of actions $A$, real rewards
and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$ and let $\mu : S \to \mathbb{R}$ be initial state weights. Let $E$ be a real
normed space, such as $\mathbb{R}^d$, let $t \mapsto \pi_t$ be a family of stochastic policies
indexed by $t \in E$ and let $x \in E$. Suppose that every action probability
$t \mapsto \pi_t(a \mid s)$ has a Fréchet derivative at $x$. Then the return
$t \mapsto \eta(\pi_t)$ (`policyObjective`) is differentiable at $x$, and the local surrogate
$t \mapsto L_{\pi_x}(\pi_t)$ around $\pi_x$ (`localSurrogate`) has at $x$ the same Fréchet
derivative.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 2, equation (4), which states
$\nabla_\theta L_{\pi_{\theta_0}}(\pi_\theta)|_{\theta = \theta_0} =
\nabla_\theta \eta(\pi_\theta)|_{\theta = \theta_0}$ for policies $\pi_\theta(a \mid s)$
differentiable in a parameter vector $\theta$. -/
theorem hasFDerivAt_localSurrogate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : S → ℝ) {π : E → StochasticPolicy S A} {x : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun t => (π t).prob s a) (D s a) x) :
    DifferentiableAt ℝ (fun t => policyObjective hM hγ0 hγ1 μ (π t)) x ∧
      HasFDerivAt (fun t => localSurrogate hM hγ0 hγ1 μ (π x) (π t))
        (fderiv ℝ (fun t => policyObjective hM hγ0 hγ1 μ (π t)) x) x := by
  have hη := hasFDerivAt_policyObjective hM hγ0 hγ1 μ hD
  refine ⟨hη.differentiableAt, ?_⟩
  rw [hη.fderiv]
  set ρ := visitationFrequency hM hγ0 hγ1 μ (π x)
  set Q := stochQValue hM hγ0 hγ1 (π x)
  set V := stochValue M γ hM hγ0 hγ1 (π x)
  -- Since the action probabilities of `π_t` sum to `1`, the surrogate is
  -- `η(π_x) + ∑ s, ρ(s) (∑ a, π_t(a | s) Q(s, a) - V(s))`.
  have hfun : (fun t => localSurrogate hM hγ0 hγ1 μ (π x) (π t)) = fun t =>
      policyObjective hM hγ0 hγ1 μ (π x) + ∑ s, ρ s * (∑ a, (π t).prob s a * Q s a - V s) := by
    funext t
    simp only [localSurrogate, advantage, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (π t).sum_prob, one_mul, ρ, Q, V]
  have hL := ((HasFDerivAt.fun_sum (u := Finset.univ) fun s _ =>
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (hD s a).mul_const (Q s a)).sub_const
      (V s)).const_mul (ρ s)).const_add (policyObjective hM hγ0 hγ1 μ (π x)))
  rw [hfun]
  convert hL using 1
  simp only [ρ, visitationFrequency, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

end Surrogate

/-! ### Distances between policies -/

section Distances

variable [Fintype A]

/-- **Maximal total variation distance between two stochastic policies.** For stochastic policies
$\pi$ and $\tilde\pi$ with states in a set $S$ and actions in a finite set $A$, the maximal total
variation distance is

$$D^{\max}_{\mathrm{TV}}(\pi, \tilde\pi) = \sup_{s \in S} D_{\mathrm{TV}}(\pi(\cdot \mid s) \,\|\,
\tilde\pi(\cdot \mid s)),$$

where $D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_{a \in A} |p(a) - q(a)|$
(`MathlibExt.Probability.MarkovMixing.tvDist`), and the supremum over an empty set of states is
$0$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 3, which defines
$D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_i |p_i - q_i|$ for discrete probability distributions
and, for its finite set of states, $D^{\max}_{\mathrm{TV}}(\pi, \tilde\pi) =
\max_s D_{\mathrm{TV}}(\pi(\cdot \mid s) \,\|\, \tilde\pi(\cdot \mid s))$, equation (7). -/
noncomputable def maxTVDist (π π' : StochasticPolicy S A) : ℝ :=
  ⨆ s, MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s)

-- Each state's total variation distance is at most the maximal one, over finitely many states.
theorem tvDist_le_maxTVDist [Finite S] (π π' : StochasticPolicy S A) (s : S) :
    MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s) ≤ maxTVDist π π' :=
  le_ciSup (f := fun s => MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s))
    (Set.finite_range _).bddAbove s

-- Over a finite nonempty set of states, the maximal total variation distance is attained.
theorem exists_maxTVDist_eq [Finite S] [Nonempty S] (π π' : StochasticPolicy S A) :
    ∃ s, MathlibExt.Probability.MarkovMixing.tvDist (π.prob s) (π'.prob s) = maxTVDist π π' :=
  exists_eq_ciSup_of_finite

variable [MeasurableSpace A]

/-- **Maximal Kullback–Leibler divergence between two stochastic policies.** For stochastic
policies $\pi$ and $\tilde\pi$ with states in a set $S$ and actions in a finite set $A$, with a
σ-algebra in which every singleton is measurable, the maximal Kullback–Leibler divergence is the
value in $[0, \infty]$

$$D^{\max}_{\mathrm{KL}}(\pi, \tilde\pi) = \sup_{s \in S} \mathrm{KL}(\pi(\cdot \mid s) \,\|\,
\tilde\pi(\cdot \mid s)),$$

where $\mathrm{KL}$ is Mathlib's Kullback–Leibler divergence `klDiv`, with the natural logarithm,
of the laws (`stdSimplexMeasure`) of the two action distributions, and the supremum over an empty
set of states is $0$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 3, which defines
$D^{\max}_{\mathrm{KL}}(\pi, \tilde\pi) = \max_s D_{\mathrm{KL}}(\pi(\cdot \mid s) \,\|\,
\tilde\pi(\cdot \mid s))$. -/
noncomputable def maxKLDiv [MeasurableSingletonClass A] (π π' : StochasticPolicy S A) : ℝ≥0∞ :=
  ⨆ s, klDiv (stdSimplexMeasure (π s)) (stdSimplexMeasure (π' s))

variable [MeasurableSingletonClass A]

-- Each state's divergence is at most the maximal one.
theorem klDiv_le_maxKLDiv (π π' : StochasticPolicy S A) (s : S) :
    klDiv (stdSimplexMeasure (π s)) (stdSimplexMeasure (π' s)) ≤ maxKLDiv π π' :=
  le_iSup (fun s => klDiv (stdSimplexMeasure (π s)) (stdSimplexMeasure (π' s))) s

-- Over a finite nonempty set of states, the maximal divergence is attained.
theorem exists_maxKLDiv_eq [Finite S] [Nonempty S] (π π' : StochasticPolicy S A) :
    ∃ s, klDiv (stdSimplexMeasure (π s)) (stdSimplexMeasure (π' s)) = maxKLDiv π π' :=
  exists_eq_ciSup_of_finite

-- The law of a probability vector `p` gives a set `B` the mass `∑ a ∈ B, p(a)`.
private theorem stdSimplexMeasure_apply (p : Convexity.StdSimplex ℝ A) (B : Set A) :
    stdSimplexMeasure p B = ∑ a ∈ (Set.toFinite B).toFinset, ENNReal.ofReal (p.weights a) := by
  have : Nonempty A := p.nonempty
  conv_lhs => rw [← Set.Finite.coe_toFinset (Set.toFinite B), ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun a _ => stdSimplexMeasure_singleton p a

-- The same mass, as a real number.
private theorem stdSimplexMeasure_real (p : Convexity.StdSimplex ℝ A) (B : Set A) :
    (stdSimplexMeasure p).real B = ∑ a ∈ (Set.toFinite B).toFinset, p.weights a := by
  rw [measureReal_def, stdSimplexMeasure_apply, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_ofReal (p.nonneg a)

/-- **Total variation distance of probability vectors as a supremum over events.** Let $A$ be a
finite nonempty set with a σ-algebra in which every singleton is measurable, and let $p$ and $q$
be probability vectors on $A$. Then

$$D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_{a \in A} |p(a) - q(a)| = \sup_{B \subseteq A}
|p(B) - q(B)|,$$

where $D_{\mathrm{TV}}$ is `MathlibExt.Probability.MarkovMixing.tvDist`,
$p(B) = \sum_{a \in B} p(a)$, and the supremum is the total variation distance
`totalVariationDist` of the laws of $p$ and $q$ (`stdSimplexMeasure`), a supremum over the
measurable sets $B$, which are all the subsets of $A$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 3, defines
$D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_i |p_i - q_i|$ for discrete probability distributions;
it does not state the supremum form. -/
theorem tvDist_eq_totalVariationDist [Nonempty A] (p q : Convexity.StdSimplex ℝ A) :
    MathlibExt.Probability.MarkovMixing.tvDist p.weights q.weights =
      totalVariationDist (stdSimplexMeasure p) (stdSimplexMeasure q) := by
  classical
  set μ := stdSimplexMeasure p
  set ν := stdSimplexMeasure q
  set s : Set A := {a | p.weights a ≤ q.weights a}
  have hs : MeasurableSet s := (Set.toFinite s).measurableSet
  -- On subsets of `s`, `μ ≤ ν`; on subsets of its complement, `ν ≤ μ`.
  have hle : ∀ t : Set A, t ⊆ s → μ t ≤ ν t := fun t ht => by
    simp only [μ, ν, stdSimplexMeasure_apply]
    exact Finset.sum_le_sum fun a ha =>
      ENNReal.ofReal_le_ofReal (ht ((Set.Finite.mem_toFinset _).1 ha))
  have hge : ∀ t : Set A, t ⊆ sᶜ → ν t ≤ μ t := fun t ht => by
    simp only [μ, ν, stdSimplexMeasure_apply]
    refine Finset.sum_le_sum fun a ha => ENNReal.ofReal_le_ofReal ?_
    have : ¬p.weights a ≤ q.weights a := ht ((Set.Finite.mem_toFinset _).1 ha)
    exact (not_le.1 this).le
  have hH : IsHahnDecomposition μ ν s :=
    { measurableSet := hs
      le_on := Measure.le_iff'.2 fun t => by
        rw [Measure.restrict_apply' hs, Measure.restrict_apply' hs]
        exact hle _ Set.inter_subset_right
      ge_on_compl := Measure.le_iff'.2 fun t => by
        rw [Measure.restrict_apply' hs.compl, Measure.restrict_apply' hs.compl]
        exact hge _ Set.inter_subset_right }
  -- Mathlib's total variation norm `tvDist μ ν` is twice the supremum over events.
  have h2 := MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist μ ν
  rw [hH.tvDist_eq] at h2
  -- `ν(s) - μ(s) + (μ(sᶜ) - ν(sᶜ)) = ∑ a, |p(a) - q(a)|`.
  have hsplit : ν.real s - μ.real s + (μ.real sᶜ - ν.real sᶜ) =
      ∑ a, |p.weights a - q.weights a| := by
    simp only [μ, ν, stdSimplexMeasure_real, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
    congr 1
    · refine Finset.sum_congr (by ext; simp [s]) fun a ha => ?_
      have : p.weights a ≤ q.weights a := by simpa [s] using ha
      rw [abs_of_nonpos (by linarith)]
      ring
    · refine Finset.sum_congr (by ext; simp [s]) fun a ha => ?_
      have : q.weights a < p.weights a := by simpa [s] using ha
      rw [abs_of_pos (by linarith)]
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two, ← hsplit, h2]
  ring

/-- **Kullback–Leibler divergence of probability vectors on a finite set.** Let $A$ be a finite set
with a σ-algebra in which every singleton is measurable, and let $p$ and $q$ be probability
vectors on $A$. If $p$ is absolutely continuous with respect to $q$, that is, $q(a) = 0$ implies
$p(a) = 0$, then the Kullback–Leibler divergence (Mathlib's `klDiv`) of the laws of $p$ and $q$
(`stdSimplexMeasure`) is the finite value

$$\mathrm{KL}(p \,\|\, q) = \sum_{a \in A} p(a) \log \frac{p(a)}{q(a)},$$

with the natural logarithm, where a term with $p(a) = 0$ is $0$; otherwise
$\mathrm{KL}(p \,\|\, q) = \infty$.

Source: J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy
Optimization*, arXiv:1502.05477v5, Section 3, uses the divergence
$D_{\mathrm{KL}}(\pi(\cdot \mid s) \,\|\, \tilde\pi(\cdot \mid s))$ of action distributions; it
does not state this formula or these conventions. -/
theorem klDiv_stdSimplexMeasure (p q : Convexity.StdSimplex ℝ A) :
    klDiv (stdSimplexMeasure p) (stdSimplexMeasure q) =
      if ∀ a, q.weights a = 0 → p.weights a = 0 then
        ENNReal.ofReal (∑ a, p.weights a * Real.log (p.weights a / q.weights a))
      else ⊤ := by
  have : Nonempty A := p.nonempty
  have hp : ∀ a, stdSimplexMeasure p {a} = ENNReal.ofReal (p.weights a) :=
    stdSimplexMeasure_singleton p
  have hq : ∀ a, stdSimplexMeasure q {a} = ENNReal.ofReal (q.weights a) :=
    stdSimplexMeasure_singleton q
  split_ifs with h
  · have hac : stdSimplexMeasure p ≪ stdSimplexMeasure q := by
      refine Measure.AbsolutelyContinuous.mk fun B _ hB => ?_
      rw [stdSimplexMeasure_apply] at hB ⊢
      refine Finset.sum_eq_zero fun a ha => ?_
      have hqa := (Finset.sum_eq_zero_iff.1 hB) a ha
      rw [ENNReal.ofReal_eq_zero] at hqa
      rw [h a (le_antisymm hqa (q.nonneg a)), ENNReal.ofReal_zero]
    have hne := klDiv_ne_top hac Integrable.of_finite
    rw [← ENNReal.ofReal_toReal hne, toReal_klDiv_eq_sum hac (by simp only [measure_univ])]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [measureReal_def, hp, hq, ENNReal.toReal_ofReal (p.nonneg a),
      ENNReal.toReal_ofReal (q.nonneg a)]
  · push Not at h
    obtain ⟨a, hqa, hpa⟩ := h
    refine klDiv_of_not_ac fun hac => hpa ?_
    have h0 := hac (by rw [hq, hqa, ENNReal.ofReal_zero] : stdSimplexMeasure q {a} = 0)
    rw [hp, ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm h0 (p.nonneg a)

end Distances

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
