/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.VTrace
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import CSLibExt.Algorithms.Lean.MDP.ImportanceSamplingEstimators
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The V-trace operator

The V-trace operator of IMPALA maps a value function `V` to
`𝓡V(x) = V(x) + ∑_{t ≥ 0} γ^t 𝔼_μ[(c_0 ⋯ c_{t-1}) ρ_t (r_t + γ V(x_{t+1}) - V(x_t)) | x_0 = x]`,
where the expectation at time `t` is over the trajectory `(x_0, a_0, …, x_{t+1})` that the
behaviour policy `μ` generates, and `ρ_t`, `c_s` are the truncated importance sampling weights of
`VTrace.nStepTarget`. The trajectory laws are `HistoryPolicy.law` of `μ` read as a
history-dependent policy, `μ.toHistoryPolicy`.

## Main definitions

* `VTrace.traceProduct`: the product `c_0 ⋯ c_{t-1}` of the trace weights along a history.
* `VTrace.operator`: the V-trace operator `𝓡`.

## Main statements

* `VTrace.abs_expectedTerm_le`: the `t`-th expectation is at most `ρ̄ B` in absolute value when
  `|r(x, a) + γ V(y) - V(x)| ≤ B` everywhere, as `𝔼_μ[c_0 ⋯ c_{t-1}] ≤ 1`; so the series is
  absolutely summable (`VTrace.summable_abs_discountedTerm`).
* `VTrace.operator_eq_tsum_mulVec`: the matrix form
  `𝓡V = V + ∑_{t ≥ 0} γ^t K^t g`, with the trace kernel
  `K(x, y) = ∑_a μ(a | x) c(x, a) p(y | x, a)` and
  `g(x) = ∑_a μ(a | x) ρ(x, a) (r(x, a) + γ ∑_y p(y | x, a) V(y) - V(x))`.

## References

* L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley,
  I. Dunning, S. Legg and K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance
  Weighted Actor-Learner Architectures*, ICML 2018, PMLR 80, supplementary material, Appendix A.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Convexity Finset Matrix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)

universe u

variable {S A : Type u}

namespace VTrace

-- The product `c_0 ⋯ c_{t-1}` of the truncated weights `c_s = min(c̄, π(a_s | x_s)/μ(a_s | x_s))`
-- along a history `(x_0, a_0, …, x_t)` of `t` transitions, `1` for `t = 0`.
noncomputable def traceProduct (cbar : ℝ) (π μ : StochasticPolicy S A) :
    (t : ℕ) → History S A t → ℝ
  | 0, _ => 1
  | t + 1, h => traceProduct cbar π μ t h.1 * truncatedRatio cbar π μ (History.last t h.1) h.2.1

-- The summand `(c_0 ⋯ c_{t-1}) ρ_t (r_t + γ V(x_{t+1}) - V(x_t))` of the operator, on a history
-- `h` of `t` transitions extended by the action `a_t = a` and the next state `x_{t+1} = y`.
noncomputable def term (P : Parameters) (M : MDP S A ℝ) (π μ : StochasticPolicy S A) (V : S → ℝ)
    (t : ℕ) (h : History S A t) (a : A) (y : S) : ℝ :=
  traceProduct P.cBar π μ t h * truncatedRatio P.rhoBar π μ (History.last t h) a *
    (M.reward (History.last t h) a + P.discount * V y - V (History.last t h))

-- A truncated weight at a nonnegative level is nonnegative.
theorem truncatedRatio_nonneg {level : ℝ} (hl : 0 ≤ level) (π μ : StochasticPolicy S A)
    (x : S) (a : A) : 0 ≤ truncatedRatio level π μ x a :=
  le_min hl (div_nonneg (π.prob_nonneg x a) (μ.prob_nonneg x a))

-- `μ(a | x) min(level, π(a | x)/μ(a | x)) ≤ π(a | x)`, also when `μ(a | x) = 0`.
theorem prob_mul_truncatedRatio_le (level : ℝ) (π μ : StochasticPolicy S A) (x : S) (a : A) :
    μ.prob x a * truncatedRatio level π μ x a ≤ π.prob x a := by
  rcases (μ.prob_nonneg x a).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact π.prob_nonneg x a
  · calc μ.prob x a * truncatedRatio level π μ x a ≤ μ.prob x a * (π.prob x a / μ.prob x a) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h.le
      _ = π.prob x a := mul_div_cancel₀ _ h.ne'

variable [Fintype S] [Fintype A] [DecidableEq S]

-- The expectation `𝔼_μ[(c_0 ⋯ c_{t-1}) ρ_t (r_t + γ V(x_{t+1}) - V(x_t)) | x_0 = x]` over the law
-- of the trajectory `(x_0, a_0, …, x_{t+1})` that `μ` generates from `x`.
noncomputable def expectedTerm (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) (t : ℕ) : ℝ :=
  ∑ p : History S A t × (A × S),
    (HistoryPolicy.law M hM (μ.toHistoryPolicy) x (t + 1) p).toReal *
      term P M π μ V t p.1 p.2.1 p.2.2

-- A history whose last action `a` has `μ(a | x) = 0` at its last state `x` before that action has
-- mass `0` under the trajectory law of `μ`.
theorem law_toReal_eq_zero_of_prob_eq_zero (M : MDP S A ℝ) (hM : M.Stochastic)
    (μ : StochasticPolicy S A) (x : S) (t : ℕ) (h : History S A t) (a : A) (y : S)
    (ha : μ.prob (History.last t h) a = 0) :
    (HistoryPolicy.law M hM μ.toHistoryPolicy x (t + 1) (h, a, y)).toReal = 0 := by
  rw [HistoryPolicy.law_toReal_apply_succ, StochasticPolicy.toHistoryPolicy_actionLaw_toReal, ha,
    mul_zero, zero_mul]

/-- **V-trace operator.** Let `M` be a Markov decision process with a finite set of states `X`, a
finite set of actions `A`, real rewards `r(x, a)` and transition probabilities `p(y | x, a)` that
are nonnegative and sum to `1` over `y`, let `0 ≤ γ < 1`, let `π` (the target policy) and `μ` (the
behaviour policy) be stationary stochastic policies and let `ρ̄ ≥ c̄ ≥ 0` be real truncation
levels. The V-trace operator `𝓡` maps `V : X → ℝ` to
`𝓡V(x) = V(x) + ∑_{t ≥ 0} γ^t 𝔼_μ[(c_0 ⋯ c_{t-1}) ρ_t (r_t + γ V(x_{t+1}) - V(x_t)) | x_0 = x]`,
where the expectation at time `t` is over the trajectory `(x_0, a_0, …, x_{t+1})` that `μ`
generates, `x_0 = x`, `a_s ∼ μ(· | x_s)` and `x_{s+1} ∼ p(· | x_s, a_s)`, with
`r_t = r(x_t, a_t)`, the truncated importance sampling weights
`ρ_t = min(ρ̄, π(a_t | x_t)/μ(a_t | x_t))` and `c_s = min(c̄, π(a_s | x_s)/μ(a_s | x_s))`, and
`c_0 ⋯ c_{t-1} = 1` for `t = 0`.

The discount and the truncation levels are a `Parameters`, the MDP is `M : MDP S A ℝ` with
`hM : M.Stochastic`, and the expectation at time `t` is the finite sum over the histories of
`t + 1` transitions weighted by their law `HistoryPolicy.law` under `μ.toHistoryPolicy`
(`expectedTerm`). The weights divide by `μ(a | x)` with the convention `x / 0 = 0`, which no
history of positive mass meets: the mass of a history is a product with a factor `μ(a | x)` for
each of its actions (`HistoryPolicy.law_toReal_apply_succ`), so it is `0` when one of them has
`μ(a | x) = 0` (`law_toReal_eq_zero_of_prob_eq_zero`). The series converges absolutely
(`summable_abs_discountedTerm`), and `operator_eq_tsum_mulVec` gives its matrix form. The source
writes the operator with the expectation outside the sum,
`𝓡V(x) = V(x) + 𝔼_μ[∑_{t ≥ 0} γ^t (c_0 ⋯ c_{t-1}) ρ_t (r_t + γ V(x_{t+1}) - V(x_t)) | x_0 = x, μ]`,
over the infinite trajectory that `μ` generates.

Source: L. Espeholt et al., *IMPALA: Scalable Distributed Deep-RL with Importance Weighted
Actor-Learner Architectures*, ICML 2018, supplementary material, Appendix A.1, equation (1) and
Theorem 1. -/
noncomputable def operator (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) : ℝ :=
  V x + ∑' t : ℕ, P.discount ^ t * expectedTerm P M hM π μ V x t

/-! ### The matrix form -/

-- The trace kernel `K(x, y) = ∑_a μ(a | x) c(x, a) p(y | x, a)` at the level `c̄`.
noncomputable def traceKernel (cbar : ℝ) (M : MDP S A ℝ) (π μ : StochasticPolicy S A) :
    Matrix S S ℝ :=
  fun x y => ∑ a, μ.prob x a * truncatedRatio cbar π μ x a * M.prob x a y

-- The expected one-step correction
-- `g(x) = ∑_a μ(a | x) ρ(x, a) (r(x, a) + γ ∑_y p(y | x, a) V(y) - V(x))` at the level `ρ̄`.
noncomputable def oneStep (rhobar γ : ℝ) (M : MDP S A ℝ) (π μ : StochasticPolicy S A)
    (V : S → ℝ) : S → ℝ :=
  fun x => ∑ a, μ.prob x a * truncatedRatio rhobar π μ x a *
    (M.reward x a + γ * ∑ y, M.prob x a y * V y - V x)

-- The law of the trajectories of length `0` from `x` is the Dirac mass at `x`.
theorem law_zero_toReal (M : MDP S A ℝ) (hM : M.Stochastic) (μ : StochasticPolicy S A)
    (x s : S) :
    (HistoryPolicy.law M hM (μ.toHistoryPolicy) x 0 s).toReal =
      if s = x then 1 else 0 := by
  rw [HistoryPolicy.law_toReal_apply]
  simp only [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, List.prod_nil, mul_one]
  by_cases hs : s = x <;> simp [hs]

-- The expectation of `(c_0 ⋯ c_{t-1}) f(x_t)` over the trajectories of `t` transitions from `x`
-- is `(K^t f)(x)`.
theorem sum_law_traceProduct_mul (cbar : ℝ) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (x : S) (t : ℕ) (f : S → ℝ) :
    ∑ h : History S A t,
        (HistoryPolicy.law M hM (μ.toHistoryPolicy) x t h).toReal *
          (traceProduct cbar π μ t h * f (History.last t h)) =
      (traceKernel cbar M π μ ^ t *ᵥ f) x := by
  induction t generalizing f with
  | zero =>
    change ∑ s : S, (HistoryPolicy.law M hM (μ.toHistoryPolicy) x 0 s).toReal *
      (1 * f s) = _
    rw [Finset.sum_eq_single x (fun s _ hs => by rw [law_zero_toReal]; simp [hs])
      (by simp),
      law_zero_toReal]
    simp
  | succ t ih =>
    change ∑ p : History S A t × (A × S),
        (HistoryPolicy.law M hM (μ.toHistoryPolicy) x (t + 1) p).toReal *
          (traceProduct cbar π μ t p.1 * truncatedRatio cbar π μ (History.last t p.1) p.2.1 *
            f p.2.2) = _
    rw [HistoryPolicy.sum_law_succ_mul M hM (μ.toHistoryPolicy) x t
      (fun h a s => traceProduct cbar π μ t h * truncatedRatio cbar π μ (History.last t h) a *
        f s)]
    rw [pow_succ, ← Matrix.mulVec_mulVec, ← ih]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    simp only [StochasticPolicy.toHistoryPolicy_actionLaw_toReal, traceKernel, Matrix.mulVec,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
    ring

-- The `t`-th expectation is `(K^t g)(x)`.
theorem expectedTerm_eq_mulVec (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) (t : ℕ) :
    expectedTerm P M hM π μ V x t =
      (traceKernel P.cBar M π μ ^ t *ᵥ oneStep P.rhoBar P.discount M π μ V) x := by
  rw [expectedTerm, ← sum_law_traceProduct_mul P.cBar M hM π μ x t]
  rw [HistoryPolicy.sum_law_succ_mul M hM (μ.toHistoryPolicy) x t
    (fun h a s => term P M π μ V t h a s)]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  simp only [StochasticPolicy.toHistoryPolicy_actionLaw_toReal, oneStep, term]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set T := traceProduct P.cBar π μ t h
  set ρ := truncatedRatio P.rhoBar π μ (History.last t h) a
  set x' := History.last t h
  have hsum : ∑ s, M.prob x' a s = 1 := hM.2 _ _
  have inner : ∑ s, M.prob x' a s * (T * ρ * (M.reward x' a + P.discount * V s - V x')) =
      T * ρ * (M.reward x' a + P.discount * ∑ s, M.prob x' a s * V s - V x') := by
    calc ∑ s, M.prob x' a s * (T * ρ * (M.reward x' a + P.discount * V s - V x'))
        = ∑ s, (T * ρ * (M.reward x' a - V x') * M.prob x' a s +
            T * ρ * P.discount * (M.prob x' a s * V s)) :=
          Finset.sum_congr rfl fun s _ => by ring
      _ = T * ρ * (M.reward x' a - V x') * ∑ s, M.prob x' a s +
            T * ρ * P.discount * ∑ s, M.prob x' a s * V s := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hsum]; ring
  rw [inner]
  ring

-- The matrix form of the V-trace operator: `𝓡V = V + ∑_{t ≥ 0} γ^t K^t g`.
theorem operator_eq_tsum_mulVec (P : Parameters) (M : MDP S A ℝ) (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) :
    operator P M hM π μ V x = V x + ∑' t : ℕ, P.discount ^ t *
      (traceKernel P.cBar M π μ ^ t *ᵥ oneStep P.rhoBar P.discount M π μ V) x := by
  simp only [operator, expectedTerm_eq_mulVec]

/-! ### Absolute summability -/

omit [DecidableEq S] in
-- At a nonnegative level, the trace kernel is nonnegative and its rows sum to at most `1`.
theorem traceKernel_nonneg {cbar : ℝ} (hc : 0 ≤ cbar) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (x y : S) : 0 ≤ traceKernel cbar M π μ x y :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (μ.prob_nonneg x a) (truncatedRatio_nonneg hc π μ x a)) (hM.1 _ _ _)

omit [DecidableEq S] in
theorem sum_traceKernel_le_one (cbar : ℝ) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (x : S) : ∑ y, traceKernel cbar M π μ x y ≤ 1 := by
  simp only [traceKernel]
  rw [Finset.sum_comm]
  calc ∑ a, ∑ y, μ.prob x a * truncatedRatio cbar π μ x a * M.prob x a y
      = ∑ a, μ.prob x a * truncatedRatio cbar π μ x a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, hM.2, mul_one]
    _ ≤ ∑ a, π.prob x a := Finset.sum_le_sum fun a _ => prob_mul_truncatedRatio_le cbar π μ x a
    _ = 1 := π.sum_prob x

-- At a nonnegative level, the powers of the trace kernel do not increase the sup norm.
theorem abs_pow_traceKernel_mulVec_le {cbar : ℝ} (hc : 0 ≤ cbar) {M : MDP S A ℝ}
    (hM : M.Stochastic) (π μ : StochasticPolicy S A) {f : S → ℝ} {B : ℝ}
    (hf : ∀ y, |f y| ≤ B) (t : ℕ) (x : S) : |(traceKernel cbar M π μ ^ t *ᵥ f) x| ≤ B := by
  induction t generalizing x with
  | zero => simpa using hf x
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hB : 0 ≤ B := (abs_nonneg _).trans (hf x)
    calc |(traceKernel cbar M π μ *ᵥ (traceKernel cbar M π μ ^ t *ᵥ f)) x|
        ≤ ∑ y, traceKernel cbar M π μ x y * |(traceKernel cbar M π μ ^ t *ᵥ f) y| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (traceKernel_nonneg hc hM π μ x y)]
      _ ≤ ∑ y, traceKernel cbar M π μ x y * B :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (ih y) (traceKernel_nonneg hc hM π μ x y)
      _ = B * ∑ y, traceKernel cbar M π μ x y := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (sum_traceKernel_le_one cbar hM π μ x) hB
      _ = B := mul_one B

omit [DecidableEq S] in
-- When `|r(x, a) + γ V(y) - V(x)| ≤ B` everywhere, `|g(x)| ≤ ρ̄ B`.
theorem abs_oneStep_le {rhobar : ℝ} (hρ : 0 ≤ rhobar) (γ : ℝ) {M : MDP S A ℝ}
    (hM : M.Stochastic) (π μ : StochasticPolicy S A) (V : S → ℝ) {B : ℝ}
    (hB : ∀ x a y, |M.reward x a + γ * V y - V x| ≤ B) (x : S) :
    |oneStep rhobar γ M π μ V x| ≤ rhobar * B := by
  have hinner : ∀ a, |M.reward x a + γ * ∑ y, M.prob x a y * V y - V x| ≤ B := by
    intro a
    have heq : M.reward x a + γ * ∑ y, M.prob x a y * V y - V x =
        ∑ y, M.prob x a y * (M.reward x a + γ * V y - V x) := by
      have hsum : ∑ y, M.prob x a y = 1 := hM.2 x a
      calc M.reward x a + γ * ∑ y, M.prob x a y * V y - V x
          = (M.reward x a - V x) * ∑ y, M.prob x a y + γ * ∑ y, M.prob x a y * V y := by
            rw [hsum]; ring
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
    rw [heq]
    calc |∑ y, M.prob x a y * (M.reward x a + γ * V y - V x)|
        ≤ ∑ y, M.prob x a y * B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (hM.1 x a y)]
          exact mul_le_mul_of_nonneg_left (hB x a y) (hM.1 x a y)
      _ = B := by rw [← Finset.sum_mul, hM.2 x a, one_mul]
  obtain ⟨a₀⟩ : Nonempty A := by
    by_contra hA
    have h := μ.sum_prob x
    rw [not_nonempty_iff] at hA
    simp at h
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x a₀ x)
  calc |oneStep rhobar γ M π μ V x|
      ≤ ∑ a, μ.prob x a * truncatedRatio rhobar π μ x a * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (μ.prob_nonneg x a)
          (truncatedRatio_nonneg hρ π μ x a))]
        exact mul_le_mul_of_nonneg_left (hinner a)
          (mul_nonneg (μ.prob_nonneg x a) (truncatedRatio_nonneg hρ π μ x a))
    _ ≤ ∑ a, μ.prob x a * rhobar * B :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (μ.prob_nonneg x a)) hB0
    _ = rhobar * B := by rw [← Finset.sum_mul, ← Finset.sum_mul, μ.sum_prob, one_mul]

-- When `|r(x, a) + γ V(y) - V(x)| ≤ B` everywhere, the `t`-th expectation is at most `ρ̄ B` in
-- absolute value.
theorem abs_expectedTerm_le (P : Parameters) {M : MDP S A ℝ} (hM : M.Stochastic)
    (π μ : StochasticPolicy S A) (V : S → ℝ) {B : ℝ}
    (hB : ∀ x a y, |M.reward x a + P.discount * V y - V x| ≤ B) (x : S) (t : ℕ) :
    |expectedTerm P M hM π μ V x t| ≤ P.rhoBar * B := by
  rw [expectedTerm_eq_mulVec]
  exact abs_pow_traceKernel_mulVec_le P.cBar_nonneg hM π μ
    (abs_oneStep_le (P.cBar_nonneg.trans P.cBar_le_rhoBar) P.discount hM π μ V hB) t x

-- The series of the operator converges absolutely.
theorem summable_abs_discountedTerm (P : Parameters) {M : MDP S A ℝ}
    (hM : M.Stochastic) (π μ : StochasticPolicy S A) (V : S → ℝ) (x : S) :
    Summable fun t : ℕ => |P.discount ^ t * expectedTerm P M hM π μ V x t| := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : S × A × S =>
    |M.reward p.1 p.2.1 + P.discount * V p.2.2 - V p.1|).bddAbove
  have hB' : ∀ x a y, |M.reward x a + P.discount * V y - V x| ≤ B :=
    fun x a y => hB ⟨(x, a, y), rfl⟩
  have hgeom := (summable_geometric_of_lt_one P.discount_nonneg P.discount_lt_one).mul_right
    (P.rhoBar * B)
  refine Summable.of_nonneg_of_le (fun t => abs_nonneg _) (fun t => ?_) hgeom
  rw [abs_mul, abs_of_nonneg (pow_nonneg P.discount_nonneg t)]
  exact mul_le_mul_of_nonneg_left (abs_expectedTerm_le P hM π μ V hB' x t)
    (pow_nonneg P.discount_nonneg t)

end VTrace

end Cslib.Algorithms.Lean.MarkovDecision
