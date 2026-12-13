/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AsymmetricREINFORCE
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp

import MathlibExt.InformationTheory.Pinsker
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convergence of expected asymmetric REINFORCE on softmax logits

Let `Y` be a finite set, `r : Y → ℝ` a reward, `μ` a behavior policy and `V < V^μ` a baseline.
Expected asymmetric REINFORCE moves the logits `l` of a softmax policy `π_l` by gradient ascent in
the expected AsymRE direction `𝔼_{y ∼ μ}[∇_l log π_l(y) (r(y) - V)]` with a learning rate `η`. On
the policies this is the multiplicative update
`π_{t+1}(y) ∝ π_t(y) exp (η (μ(y)(r(y) - V) - (V^μ - V) π_t(y)))`. This module proves that for
`0 < η ≤ 1 / (V^μ - V)` the iterates converge to the limit policy `T_V μ` of Arnal, Narozniak,
Cabannes, Tang, Kempe and Munos, the first case of their Theorem 4.2
(`tendsto_weights_softmaxLogits`).

## Main definitions

* `softmaxFamily e`: the softmax policies on `Y` with logits in `ℝ^d`, read through `e : Y ≃ Fin d`.
* `softmaxLogits μ r V e η θ₀`: the logits of expected asymmetric REINFORCE from `θ₀`.

## Main statements

* `direction_softmaxFamily_apply`: the expected AsymRE direction of the softmax family is
  `μ(y)(r(y) - V) - (V^μ - V) π_θ(y)` at the coordinate of `y`.
* `tendsto_weights_softmaxLogits`: the convergence of the iterates to `T_V μ`.

Without a bound on the learning rate the iterates need not converge: with constant rewards, where
`T_V μ = μ`, and `η` large, the logits can cycle with period two (the tests give one with
`η = 4 log 3 > 1 / (V^μ - V) = 1`, alternating between the policies `(3/4, 1/4)` and
`(1/4, 3/4)`).

## Implementation notes

The update is entropic mirror ascent on the concave function
`Φ(π) = ∑_y μ(y)(r(y) - V) π(y) - (V^μ - V) / 2 ∑_y π(y)²` of the simplex, whose maximizer is
`T_V μ` (`sum_mul_sub_limitPolicy_nonpos`, its first-order condition). Writing `b = V^μ - V`,
one step decreases the Kullback–Leibler divergence `KL(T_V μ ‖ π_t)` by at least
`η b / 2 ‖π_t - T_V μ‖²` when `η b ≤ 1`: the step's own divergence `KL(π_{t+1} ‖ π_t)` is at least
`‖π_{t+1} - π_t‖² / 2` by Pinsker's inequality, and this absorbs the curvature term
`η b / 2 ‖π_{t+1} - π_t‖²` (`kl_step`). The squared distances are then summable, so they tend to
`0`. The argument covers every baseline `V < V^μ`, also when `T_V μ` gives some responses
probability `0`, and every behavior policy, with or without full support.

## References

* C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric REINFORCE for
  off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural
  Information Processing Systems 38 (NeurIPS 2025), Theorem 4.2 and Appendix A.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.AsymmetricREINFORCE

open Convexity Finset Filter Topology
open scoped Gradient

variable {Y : Type*} [Fintype Y]

/-! ### The Kullback–Leibler step -/

-- The Kullback–Leibler divergence `∑ y, p(y) log (p(y) / q(y))` of two weight vectors.
private noncomputable def kl (p q : Y → ℝ) : ℝ :=
  ∑ y, p y * Real.log (p y / q y)

-- `∑ (p - q)² ≤ 2 KL(p ‖ q)` for a probability vector `p` and a positive one `q` (Pinsker).
private lemma sum_sq_le_two_mul_kl [Nonempty Y] (p q : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y)
    (hq : ∀ y, 0 < q y) (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) :
    ∑ y, (p y - q y) ^ 2 ≤ 2 * kl p q := by
  have hpinsker := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg p q
    hp0 hq hp1 hq1
  have hsq : ∑ y, (p y - q y) ^ 2 ≤ (∑ y, |p y - q y|) ^ 2 := by
    rw [sq, sum_mul]
    refine sum_le_sum fun y _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun y => |p y - q y|) (fun y _ => abs_nonneg _) (mem_univ y))
      (abs_nonneg _)
  exact hsq.trans hpinsker

-- One step of entropic mirror ascent on `Φ(π) = ∑ a π - (b/2) ∑ π²` brings the iterate closer to a
-- maximizer `p` in Kullback–Leibler divergence, when `0 ≤ η b ≤ 1`.
private lemma kl_step [Nonempty Y] (a : Y → ℝ) {b η C : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hηb : η * b ≤ 1) (p P P' : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hP : ∀ y, 0 < P y) (hP' : ∀ y, 0 < P' y) (hP'1 : ∑ y, P' y = 1) (hP1 : ∑ y, P y = 1)
    (hlog : ∀ y, Real.log (P' y) = Real.log (P y) + η * (a y - b * P y) - C)
    (hopt : ∑ y, (a y - b * p y) * (P' y - p y) ≤ 0) :
    kl p P' ≤ kl p P - η * b / 2 * ∑ y, (P y - p y) ^ 2 := by
  set g : Y → ℝ := fun y => a y - b * P y
  -- `KL(p ‖ P') = KL(p ‖ P) - η ∑ p g + C`.
  have h1 : kl p P' = kl p P - η * ∑ y, p y * g y + C := by
    have hterm : ∀ y, p y * Real.log (p y / P' y) =
        p y * Real.log (p y / P y) - η * (p y * g y) + C * p y := by
      intro y
      rcases (hp0 y).eq_or_lt with h | h
      · rw [← h]; ring
      · rw [Real.log_div h.ne' (hP' y).ne', Real.log_div h.ne' (hP y).ne', hlog y]
        simp only [g]
        ring
    simp only [kl, hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1]
    ring
  -- `KL(P' ‖ P) = η ∑ P' g - C`.
  have h2 : kl P' P = η * ∑ y, P' y * g y - C := by
    have hterm : ∀ y, P' y * Real.log (P' y / P y) = η * (P' y * g y) - C * P' y := by
      intro y
      rw [Real.log_div (hP' y).ne' (hP y).ne', hlog y]
      simp only [g]
      ring
    simp only [kl, hterm, sum_sub_distrib, ← mul_sum, hP'1]
    ring
  have h3 := sum_sq_le_two_mul_kl P' P (fun y => (hP' y).le) hP hP'1 hP1
  set A := ∑ y, (a y - b * p y) * (P' y - p y)
  set S1 := ∑ y, (P' y - P y) ^ 2
  set S2 := ∑ y, (P' y - p y) ^ 2
  set S3 := ∑ y, (P y - p y) ^ 2
  have hsplit : ∑ y, P' y * g y - ∑ y, p y * g y = A + b / 2 * (S1 - S2 - S3) := by
    simp only [A, S1, S2, S3, g, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have hS1 : 0 ≤ S1 := sum_nonneg fun y _ => sq_nonneg _
  have hS2 : 0 ≤ S2 := sum_nonneg fun y _ => sq_nonneg _
  have hηA : η * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη hopt
  have hηbS2 : 0 ≤ η * b * S2 := mul_nonneg (mul_nonneg hη hb) hS2
  have h1S1 : 0 ≤ (1 - η * b) * S1 := mul_nonneg (by linarith) hS1
  have hC : C = η * ∑ y, P' y * g y - kl P' P := by linarith
  rw [h1, hC]
  nlinarith [hsplit]

/-! ### The maximizer -/

-- `T_V μ` maximizes `Φ(π) = ∑ a π - (b/2) ∑ π²` on the simplex, with `a(y) = μ(y)(r(y) - V)` and
-- `b = V^μ - V`: its first-order condition `∑ (a - b T_V μ)(q - T_V μ) ≤ 0` holds for every
-- probability vector `q`.
private lemma sum_mul_sub_limitPolicy_nonpos (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (q : Y → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) :
    ∑ y, (μ.weights y * (r y - V) - (expectedReward r μ - V) * (limitPolicy μ r V hV).weights y)
      * (q y - (limitPolicy μ r V hV).weights y) ≤ 0 := by
  set b := expectedReward r μ - V
  set τ := threshold μ r V hV
  set a : Y → ℝ := fun y => μ.weights y * (r y - V)
  have hb : 0 < b := sub_pos.2 hV
  have hw : ∀ y, b * (limitPolicy μ r V hV).weights y = max (a y - τ) 0 := by
    intro y
    rw [limitPolicy_weights]
    exact mul_div_cancel₀ _ hb.ne'
  -- `a - b T_V μ = min a τ`, which is `τ` where `T_V μ` is positive.
  have hmin : ∀ y, a y - b * (limitPolicy μ r V hV).weights y = min (a y) τ := by
    intro y
    rw [hw]
    rcases le_total (a y) τ with h | h
    · rw [max_eq_right (by linarith), min_eq_left h]; ring
    · rw [max_eq_left (by linarith), min_eq_right h]; ring
  have hle : ∑ y, min (a y) τ * q y ≤ τ := by
    calc ∑ y, min (a y) τ * q y ≤ ∑ y, τ * q y :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (hq0 y)
      _ = τ := by rw [← mul_sum, hq1, mul_one]
  have heq : ∑ y, min (a y) τ * (limitPolicy μ r V hV).weights y = τ := by
    calc ∑ y, min (a y) τ * (limitPolicy μ r V hV).weights y =
          ∑ y, τ * (limitPolicy μ r V hV).weights y := by
          refine sum_congr rfl fun y _ => ?_
          rcases le_total (a y) τ with h | h
          · have : (limitPolicy μ r V hV).weights y = 0 := by
              have := hw y
              rw [max_eq_right (by linarith)] at this
              exact (mul_eq_zero.1 this).resolve_left hb.ne'
            rw [this, mul_zero, mul_zero]
          · rw [min_eq_right h]
      _ = τ := by rw [← mul_sum, StdSimplex.total_of_fintype, mul_one]
  calc ∑ y, (a y - b * (limitPolicy μ r V hV).weights y) * (q y - (limitPolicy μ r V hV).weights y)
      = ∑ y, min (a y) τ * q y - ∑ y, min (a y) τ * (limitPolicy μ r V hV).weights y := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by rw [hmin y]; ring
    _ ≤ 0 := by linarith

/-! ### The softmax family and the iterates -/

variable {d : ℕ}

-- The log-probability `x(e y) - log ∑_j exp x(j)` of the response `y` under the softmax of the
-- logits `x : Fin d → ℝ`.
private noncomputable def logSoftmax (e : Y ≃ Fin d) (y : Y) (x : Fin d → ℝ) : ℝ :=
  x (e y) - Real.logSumExp x

omit [Fintype Y] in
-- Its derivative is `v ↦ v ⬝ (δ_{e y} - softmax x)`.
private lemma hasFDerivAt_logSoftmax [Nonempty Y] (e : Y ≃ Fin d) (y : Y) (x : Fin d → ℝ) :
    HasFDerivAt (logSoftmax e y) (Real.dotL (Pi.single (e y) 1 - Real.softmax x)) x := by
  have : Nonempty (Fin d) := ⟨e (Classical.arbitrary Y)⟩
  have h := (hasFDerivAt_apply (e y) x).sub (Real.hasFDerivAt_logSumExp x)
  have hD : Real.dotL (Pi.single (e y) 1 - Real.softmax x) =
      ContinuousLinearMap.proj (e y) - Real.dotL (Real.softmax x) := by
    ext v
    simp [Real.dotL_apply, dotProduct_sub, dotProduct_single]
  rw [hD]
  exact h

-- The softmax on `Y` of the logits `θ(e ·)` is the softmax on `Fin d` of `θ`, read through `e`.
private lemma softmax_comp (e : Y ≃ Fin d) (x : Fin d → ℝ) (y : Y) :
    Real.softmax (fun y => x (e y)) y = Real.softmax x (e y) := by
  simp only [Real.softmax]
  rw [e.sum_comp (fun j => Real.exp (x j))]

-- The softmax policy of the logits `θ ∈ ℝ^d`, read as logits on `Y` through `e : Y ≃ Fin d`:
-- `π_θ(y) = exp θ(e y) / ∑_{y'} exp θ(e y')`.
@[nolint docBlame]
noncomputable def softmaxFamily [Nonempty Y] (e : Y ≃ Fin d) : PositivePolicyFamily Y d where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  policy θ := Real.softmaxDist fun y => θ (e y)
  pos θ _ y := by simpa using Real.softmax_pos _ y
  differentiableAt_log θ _ y := by
    have heq : (fun θ' : EuclideanSpace ℝ (Fin d) =>
        Real.log ((Real.softmaxDist fun y => θ' (e y)).weights y)) =
        fun θ' => logSoftmax e y (WithLp.ofLp θ') := by
      funext θ'
      rw [Real.softmaxDist_weights, Real.log_softmax, logSoftmax]
      simp only [Real.logSumExp]
      rw [e.sum_comp (fun j => Real.exp (WithLp.ofLp θ' j))]
    rw [heq]
    exact ((hasFDerivAt_logSoftmax e y _).comp θ
      (EuclideanSpace.equiv (Fin d) ℝ).hasFDerivAt).differentiableAt

-- The log-probability of `y` under the softmax family is `logSoftmax`.
private lemma log_weights_softmaxFamily [Nonempty Y] (e : Y ≃ Fin d) (y : Y) :
    (fun θ' : EuclideanSpace ℝ (Fin d) => Real.log (((softmaxFamily e).policy θ').weights y)) =
      fun θ' => logSoftmax e y (WithLp.ofLp θ') := by
  funext θ'
  change Real.log ((Real.softmaxDist fun y => θ' (e y)).weights y) = _
  rw [Real.softmaxDist_weights, Real.log_softmax, logSoftmax]
  simp only [Real.logSumExp]
  rw [e.sum_comp (fun j => Real.exp (WithLp.ofLp θ' j))]

-- The probability of `y` under the softmax family is the softmax of the logits at `e y`.
theorem weights_softmaxFamily [Nonempty Y] (e : Y ≃ Fin d) (θ : EuclideanSpace ℝ (Fin d))
    (y : Y) : ((softmaxFamily e).policy θ).weights y = Real.softmax (WithLp.ofLp θ) (e y) := by
  change (Real.softmaxDist fun y => θ (e y)).weights y = _
  rw [Real.softmaxDist_weights]
  exact softmax_comp e (WithLp.ofLp θ) y

-- The gradient of `θ ↦ log π_θ(y)` is `δ_{e y} - softmax θ`.
private lemma gradient_log_softmaxFamily [Nonempty Y] (e : Y ≃ Fin d) (y : Y)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun θ' => Real.log (((softmaxFamily e).policy θ').weights y)) θ =
      WithLp.toLp 2 (Pi.single (e y) 1 - Real.softmax (WithLp.ofLp θ)) := by
  rw [log_weights_softmaxFamily]
  have h := Real.hasGradientAt_ofLp (hasFDerivAt_logSoftmax e y (WithLp.ofLp θ))
  rw [WithLp.toLp_ofLp] at h
  exact h.gradient

-- The expected AsymRE direction of the softmax family, coordinate `j`:
-- `μ(y)(r(y) - V) - (V^μ - V) π_θ(y)` for `y = e⁻¹ j`.
theorem direction_softmaxFamily_apply [Nonempty Y] (μ : StdSimplex ℝ Y) (r : Y → ℝ)
    (V : ℝ) (e : Y ≃ Fin d) (θ : (softmaxFamily e).domain) (j : Fin d) :
    direction μ r V (softmaxFamily e) θ j =
      μ.weights (e.symm j) * (r (e.symm j) - V) -
        (expectedReward r μ - V) * Real.softmax (WithLp.ofLp θ.1) j := by
  simp only [direction, gradient_log_softmaxFamily]
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← sum_weight_mul_sub μ r V, sum_mul, eq_sub_iff_add_eq, ← sum_add_distrib,
    Finset.sum_eq_single (e.symm j)]
  · simp only [Equiv.apply_symm_apply, Pi.single_eq_same]
    ring
  · intro y _ hy
    have : e y ≠ j := fun h => hy (by rw [← h, Equiv.symm_apply_apply])
    simp [Ne.symm this]
  · simp

-- The logits of expected asymmetric REINFORCE on the softmax family, with learning rate `η`, from
-- the logits `θ₀`: `θ_{t+1} = θ_t + η • direction(θ_t)`.
@[nolint docBlame]
noncomputable def softmaxLogits [Nonempty Y] (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (e : Y ≃ Fin d) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 => softmaxLogits μ r V e η θ₀ t +
      η • direction μ r V (softmaxFamily e) ⟨softmaxLogits μ r V e η θ₀ t, trivial⟩

theorem softmaxLogits_zero [Nonempty Y] (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (e : Y ≃ Fin d) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) : softmaxLogits μ r V e η θ₀ 0 = θ₀ :=
  rfl

theorem softmaxLogits_succ [Nonempty Y] (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (e : Y ≃ Fin d) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    softmaxLogits μ r V e η θ₀ (t + 1) = softmaxLogits μ r V e η θ₀ t +
      η • direction μ r V (softmaxFamily e) ⟨softmaxLogits μ r V e η θ₀ t, trivial⟩ :=
  rfl

-- One step multiplies `π_t(y)` by `exp (η (μ(y)(r(y) - V) - (V^μ - V) π_t(y)))` and normalizes: in
-- logarithms, up to a constant `C` independent of `y`.
private lemma log_weights_softmaxLogits_succ [Nonempty Y] (μ : StdSimplex ℝ Y) (r : Y → ℝ)
    (V : ℝ) (e : Y ≃ Fin d) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ C : ℝ, ∀ y,
      Real.log (((softmaxFamily e).policy (softmaxLogits μ r V e η θ₀ (t + 1))).weights y) =
        Real.log (((softmaxFamily e).policy (softmaxLogits μ r V e η θ₀ t)).weights y) +
          η * (μ.weights y * (r y - V) - (expectedReward r μ - V) *
            ((softmaxFamily e).policy (softmaxLogits μ r V e η θ₀ t)).weights y) - C := by
  set θ := softmaxLogits μ r V e η θ₀ t
  refine ⟨Real.logSumExp (WithLp.ofLp (softmaxLogits μ r V e η θ₀ (t + 1))) -
    Real.logSumExp (WithLp.ofLp θ), fun y => ?_⟩
  have hlog := congrFun (log_weights_softmaxFamily e y)
  rw [hlog, hlog, logSoftmax, logSoftmax, weights_softmaxFamily]
  have hstep : WithLp.ofLp (softmaxLogits μ r V e η θ₀ (t + 1)) (e y) =
      WithLp.ofLp θ (e y) + η * direction μ r V (softmaxFamily e) ⟨θ, trivial⟩ (e y) := rfl
  rw [hstep, direction_softmaxFamily_apply, Equiv.symm_apply_apply]
  ring

/-- **Expected asymmetric REINFORCE on softmax logits converges to the limit policy.** Let $Y$ be a
finite set, let $r : Y \to \mathbb{R}$ be a reward, let the behavior policy $\mu$ be a probability
distribution on $Y$, and let $V$ be a baseline with $V < V^\mu = \mathbb{E}_{y \sim \mu}[r(y)]$.
Consider the softmax policy representation $\pi_l(y) = e^{l(y)} / \sum_{y'} e^{l(y')}$ on $Y$, whose
parameters are the logits $\{l(y)\}_{y \in Y}$, and the expected asymmetric REINFORCE algorithm with
respect to the logits: starting from any logits $l_0$, it moves the logits by gradient ascent in the
expected AsymRE direction with learning rate $\eta$,

$$
l_{t+1} = l_t + \eta \, \mathbb{E}_{y \sim \mu}\bigl[\nabla_l \log \pi_{l_t}(y) \, (r(y) - V)\bigr],
$$

with successive iterates $\pi^t_{\mu,V} = \pi_{l_t}$. If $0 < \eta \le 1/(V^\mu - V)$, then
$\pi^t_{\mu,V}(y)$ converges, as $t \to \infty$ and for every $y \in Y$, to

$$\pi^*_{\mu,V}(y) = \frac{\bigl(\mu(y)(r(y) - V) - \tau_{\mu,V}\bigr)^+}{V^\mu - V},$$

where $\tau_{\mu,V}$ is the real number uniquely characterized by
$\sum_{y \in Y} \bigl(\mu(y)(r(y) - V) - \tau_{\mu,V}\bigr)^+ = V^\mu - V$, and $x^+ = \max(x, 0)$.

In Lean the logits are a vector $\theta \in \mathbb{R}^d$ of `EuclideanSpace ℝ (Fin d)`, read as
logits on $Y$ through an enumeration `e : Y ≃ Fin d`, $l(y) = \theta(e(y))$; the softmax policies
are `softmaxFamily e`, the expected AsymRE direction is `direction`, the iterates are
`softmaxLogits μ r V e η θ₀`, the limit distribution is `limitPolicy μ r V hV` and
$\tau_{\mu,V}$ is `threshold`.

Source: C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric
REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*,
NeurIPS 2025, Theorem 4.2, the case $V < V^\mu$ (p. 5). The printed theorem assumes that $\mu$ has
support $Y$ and fixes no learning rate. The hypothesis $0 < \eta \le 1/(V^\mu - V)$ is added here,
as the source's proof uses the strict bound: "As a consequence, as long as
$\eta < 1/b = 1/(V^\mu - V)$, the gradient ascent converges to the same point as the gradient
flow." (Appendix A.1, p. 20; arXiv:2506.20520v2, p. 17). The support of $\mu$ is not assumed
here. -/
theorem tendsto_weights_softmaxLogits [Nonempty Y] (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (e : Y ≃ Fin d) {η : ℝ} (hη : 0 < η)
    (hηb : η ≤ 1 / (expectedReward r μ - V)) (θ₀ : EuclideanSpace ℝ (Fin d)) (y : Y) :
    Tendsto (fun t => ((softmaxFamily e).policy (softmaxLogits μ r V e η θ₀ t)).weights y) atTop
      (𝓝 ((limitPolicy μ r V hV).weights y)) := by
  set b := expectedReward r μ - V with hb_def
  have hb : 0 < b := sub_pos.2 hV
  have hηb' : η * b ≤ 1 := by rwa [le_div_iff₀ hb] at hηb
  set P : ℕ → Y → ℝ := fun t y =>
    ((softmaxFamily e).policy (softmaxLogits μ r V e η θ₀ t)).weights y with hP_def
  set p : Y → ℝ := fun y => (limitPolicy μ r V hV).weights y with hp_def
  have hP : ∀ t y, 0 < P t y := fun t y => (softmaxFamily e).pos _ trivial y
  have hP1 : ∀ t, ∑ y, P t y = 1 := fun t => StdSimplex.total_of_fintype _
  have hp0 : ∀ y, 0 ≤ p y := fun y => (limitPolicy μ r V hV).nonneg y
  have hp1 : ∑ y, p y = 1 := StdSimplex.total_of_fintype _
  set D : ℕ → ℝ := fun t => kl p (P t) with hD_def
  set c : ℕ → ℝ := fun t => η * b / 2 * ∑ y, (P t y - p y) ^ 2 with hc_def
  -- The divergence from the limit policy decreases by `c t` at each step.
  have hstep : ∀ t, D (t + 1) ≤ D t - c t := by
    intro t
    obtain ⟨C, hC⟩ := log_weights_softmaxLogits_succ μ r V e η θ₀ t
    exact kl_step (fun y => μ.weights y * (r y - V)) hb.le hη.le hηb' p (P t) (P (t + 1)) hp0
      hp1 (hP t) (hP (t + 1)) (hP1 (t + 1)) (hP1 t) hC
      (sum_mul_sub_limitPolicy_nonpos μ r hV (P (t + 1)) (fun y => (hP _ y).le) (hP1 _))
  have hD0 : ∀ t, 0 ≤ D t := fun t => by
    have h1 := sum_sq_le_two_mul_kl p (P t) hp0 (hP t) hp1 (hP1 t)
    have h2 : 0 ≤ ∑ y, (p y - P t y) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    change 0 ≤ kl p (P t)
    linarith
  have hk : 0 < η * b / 2 := by positivity
  have hc0 : ∀ t, 0 ≤ c t := fun t => mul_nonneg hk.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hsum : ∀ n, ∑ t ∈ range n, c t ≤ D 0 := by
    have h : ∀ n, ∑ t ∈ range n, c t ≤ D 0 - D n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ]; linarith [hstep n]
    intro n
    linarith [h n, hD0 n]
  have hc : Tendsto c atTop (𝓝 0) := (summable_of_sum_range_le hc0 hsum).tendsto_atTop_zero
  have hc' : Tendsto (fun t => c t / (η * b / 2)) atTop (𝓝 0) := by
    have h := hc.div_const (η * b / 2)
    rwa [zero_div] at h
  have hsq : Tendsto (fun t => (P t y - p y) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_) hc'
    rw [le_div_iff₀ hk]
    have h := single_le_sum (f := fun z => (P t z - p z) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ y)
    change (P t y - p y) ^ 2 * (η * b / 2) ≤ η * b / 2 * ∑ y, (P t y - p y) ^ 2
    nlinarith
  have habs : Tendsto (fun t => |P t y - p y|) atTop (𝓝 0) := by
    have h := hsq.sqrt
    simpa [Real.sqrt_sq_eq_abs] using h
  have h := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa using h.add_const (p y)

end Cslib.MachineLearning.AsymmetricREINFORCE
