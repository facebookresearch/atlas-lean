/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# PPO clipped surrogate objective

Proximal policy optimization (PPO) updates a parametrized policy `π_θ` from a finite batch of
timesteps `t`, with states `s_t`, actions `a_t` and advantage estimates `Â_t`, collected by running
the policy `π_θold`. The ratio of the new and the old policy at a sampled pair is
`r_t(θ) = π_θ(a_t | s_t) / π_θold(a_t | s_t)` (`ratio`), the conservative surrogate is
`L^CPI(θ) = Ê_t [r_t(θ) Â_t]` (`conservativeSurrogate`) and, for a clipping parameter `ε`, the
clipped surrogate objective is

`L^CLIP(θ) = Ê_t [min (r_t(θ) Â_t) (clip (r_t(θ), 1 - ε, 1 + ε) Â_t)]` (`clippedSurrogate`),

where `clip (u, a, b) = min (max u a) b` and `Ê_t` is the average over the batch
(`Finset.expect`). The policy enters only through the real numbers `π θ s a`, so the same
definitions serve a finite action set, where `π_θ(· | s)` is a probability mass function, and
`ℝ^m`, where it is a density. The parameter `θ` lies in any type, and in a real normed space,
such as `ℝ^d`, for derivatives.

## Main results

* `clippedSurrogate`: the clipped surrogate objective `L^CLIP`.
* `clipTerm_eq_ite`: for `ε ≥ 0`, each term `min (r Â) (clip (r, 1 - ε, 1 + ε) Â)` equals
  `(1 - ε) Â` when `r ≤ 1 - ε` and `Â < 0`, equals `(1 + ε) Â` when `r ≥ 1 + ε` and `Â > 0`, and
  equals `r Â` otherwise.
* `eventually_clipTerm_ratio_eq_and_hasFDerivAt`: for `ε ≥ 0`, where one of the first two cases
  holds with strict inequality at `θ₀` and `θ ↦ r_t(θ)` is continuous at `θ₀`, the term is
  constant near `θ₀`, so it has derivative `0` at `θ₀`.
* `ae_forall_pos_of_map_eq_compProd`: for a jointly measurable old-policy mass or density
  `(s, a) ↦ π θold s a`, a reference measure `ν` on the actions (the counting measure on a finite
  set, or Lebesgue measure on `ℝ^m`) and a kernel `κ` such that `κ s` has density
  `a ↦ max (π θold s a) 0` with respect to `ν`, if each measurable pair `(s_t, a_t)` has joint law
  `μ_t ⊗ κ` for a measure `μ_t` on the states (for a probability measure and a Markov kernel, the
  action is drawn from `π_θold(· | s_t)` given the state), then for almost every outcome
  `π_θold(a_t | s_t) > 0` for every `t`, since a mass function or a density vanishes only on a null
  set of the measure it defines.

## Further results

* `hasGradientAt_clipTerm_ratio`: `eventually_clipTerm_ratio_eq_and_hasFDerivAt` with the
  gradient, in a real Hilbert space such as `ℝ^d`.
* `ratio_self`: `r_t(θold) = 1` when `π_θold(a_t | s_t) ≠ 0`.
* `clippedSurrogate_le_conservativeSurrogate`, `clippedSurrogate_self`,
  `clippedSurrogate_eventuallyEq` and `hasFDerivAt_clippedSurrogate_iff`: each term is at most
  `r_t(θ) Â_t`, so `L^CLIP ≤ L^CPI`. When every `π_θold(a_t | s_t)` is nonzero, the two agree at
  `θold` for `ε ≥ 0`; for `ε > 0` and ratios continuous at `θold`, they agree on a neighbourhood
  of `θold`, so that, for every `D`, one has Fréchet derivative `D` at `θold` exactly when the
  other does.

Source: J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov, *Proximal Policy
Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017, Sections 2.1 and 3, equations (6)
and (7); Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, Proceedings of the 35th
Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115, Section 4, equations
(4) to (7b).
-/

@[expose] public section

namespace Cslib.MachineLearning.PPO

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Θ S A T : Type*}

/-! ### The terms -/

-- The term `min (r Â) (clip (r, 1 - ε, 1 + ε) Â)` of the clipped surrogate objective, for a
-- ratio `r` and an advantage estimate `Â`, where `clip (u, a, b) = min (max u a) b`. For `ε ≥ 0`
-- the clip is the value of Mathlib's `Set.projIcc` onto `[1 - ε, 1 + ε]`, which needs a proof of
-- `1 - ε ≤ 1 + ε`; this formula takes any real `ε`.
def clipTerm (ε r adv : ℝ) : ℝ :=
  min (r * adv) (min (max r (1 - ε)) (1 + ε) * adv)

-- A term is at most the unclipped product `r Â`.
theorem clipTerm_le_mul (ε r adv : ℝ) : clipTerm ε r adv ≤ r * adv :=
  min_le_left _ _

-- For `ε ≥ 0`, `r ≤ 1 - ε` and `Â < 0`, the term is `(1 - ε) Â`.
theorem clipTerm_of_le_of_neg {ε r adv : ℝ} (hε : 0 ≤ ε) (hr : r ≤ 1 - ε) (hadv : adv < 0) :
    clipTerm ε r adv = (1 - ε) * adv := by
  rw [clipTerm, max_eq_right hr, min_eq_left (show 1 - ε ≤ 1 + ε by linarith),
    min_eq_right (mul_le_mul_of_nonpos_right hr hadv.le)]

-- For `ε ≥ 0`, `r ≥ 1 + ε` and `Â > 0`, the term is `(1 + ε) Â`.
theorem clipTerm_of_ge_of_pos {ε r adv : ℝ} (hε : 0 ≤ ε) (hr : 1 + ε ≤ r) (hadv : 0 < adv) :
    clipTerm ε r adv = (1 + ε) * adv := by
  rw [clipTerm, max_eq_left (show 1 - ε ≤ r by linarith), min_eq_right hr,
    min_eq_right (mul_le_mul_of_nonneg_right hr hadv.le)]

-- For `1 - ε ≤ r ≤ 1 + ε`, the clip leaves `r` as it is and the term is `r Â`.
theorem clipTerm_of_mem_Icc {ε r adv : ℝ} (h₁ : 1 - ε ≤ r) (h₂ : r ≤ 1 + ε) :
    clipTerm ε r adv = r * adv := by
  rw [clipTerm, max_eq_left h₁, min_eq_left h₂, min_self]

/-- **Piecewise form of the terms of the PPO clipped surrogate.** Let $\epsilon \ge 0$, and let
$r$ and $\hat A$ be real numbers, a ratio and an advantage estimate. The term
$\min(r \hat A, \mathrm{clip}(r, 1-\epsilon, 1+\epsilon)\, \hat A)$ of the clipped surrogate
objective (`clippedSurrogate`), where $\mathrm{clip}(u, a, b) = \min(\max(u, a), b)$, equals
$(1-\epsilon)\hat A$ when $r \le 1-\epsilon$ and $\hat A < 0$, equals $(1+\epsilon)\hat A$ when
$r \ge 1+\epsilon$ and $\hat A > 0$, and equals $r \hat A$ otherwise.

Source: Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, Proceedings of the 35th
Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115, Section 4, equations
(4), (5), (7a) and (7b), which take $0 < \epsilon < 1$. -/
theorem clipTerm_eq_ite {ε : ℝ} (hε : 0 ≤ ε) (r adv : ℝ) :
    clipTerm ε r adv =
      if r ≤ 1 - ε ∧ adv < 0 then (1 - ε) * adv
      else if 1 + ε ≤ r ∧ 0 < adv then (1 + ε) * adv
      else r * adv := by
  split_ifs with h₁ h₂
  · exact clipTerm_of_le_of_neg hε h₁.1 h₁.2
  · exact clipTerm_of_ge_of_pos hε h₂.1 h₂.2
  · refine min_eq_left ?_
    rcases le_or_gt r (1 - ε) with hr | hr
    · have hadv : 0 ≤ adv := not_lt.mp fun h => h₁ ⟨hr, h⟩
      rw [max_eq_right hr, min_eq_left (show 1 - ε ≤ 1 + ε by linarith)]
      exact mul_le_mul_of_nonneg_right hr hadv
    · rcases le_or_gt (1 + ε) r with hr' | hr'
      · have hadv : adv ≤ 0 := not_lt.mp fun h => h₂ ⟨hr', h⟩
        rw [max_eq_left hr.le, min_eq_right hr']
        exact mul_le_mul_of_nonpos_right hr' hadv
      · rw [max_eq_left hr.le, min_eq_left hr'.le]

-- Beyond the clipping range, with the matching sign of `Â`, a term is locally constant: for
-- `ε ≥ 0`, if `r : X → ℝ` is continuous at `x₀`, and `r x₀ < 1 - ε` with `Â < 0` or
-- `r x₀ > 1 + ε` with `Â > 0`, then `x ↦ clipTerm ε (r x) Â` takes its value at `x₀` on a
-- neighbourhood of `x₀`.
theorem eventually_clipTerm_eq {X : Type*} [TopologicalSpace X] {r : X → ℝ} {x₀ : X}
    {ε adv : ℝ} (hε : 0 ≤ ε) (hr : ContinuousAt r x₀)
    (h : r x₀ < 1 - ε ∧ adv < 0 ∨ 1 + ε < r x₀ ∧ 0 < adv) :
    ∀ᶠ x in 𝓝 x₀, clipTerm ε (r x) adv = clipTerm ε (r x₀) adv := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · filter_upwards [hr.eventually_lt_const h₁] with x hx
    rw [clipTerm_of_le_of_neg hε hx.le h₂, clipTerm_of_le_of_neg hε h₁.le h₂]
  · filter_upwards [hr.eventually_const_lt h₁] with x hx
    rw [clipTerm_of_ge_of_pos hε hx.le h₂, clipTerm_of_ge_of_pos hε h₁.le h₂]

/-! ### The ratio and the surrogates -/

-- The ratio `r_t(θ) = π_θ(a_t | s_t) / π_θold(a_t | s_t)` at the timestep `t` of a batch with
-- states `s` and actions `a`, for a real function `π θ s a` standing for the mass or density
-- `π_θ(a | s)` of a policy; a quotient by `0` is `0`.
noncomputable def ratio (π : Θ → S → A → ℝ) (θold : Θ) (s : T → S) (a : T → A) (t : T)
    (θ : Θ) : ℝ :=
  π θ (s t) (a t) / π θold (s t) (a t)

-- `r_t(θold) = 1` when `π_θold(a_t | s_t) ≠ 0`.
theorem ratio_self {π : Θ → S → A → ℝ} {θold : Θ} {s : T → S} {a : T → A} {t : T}
    (h : π θold (s t) (a t) ≠ 0) : ratio π θold s a t θold = 1 :=
  div_self h

section Surrogates

variable [Fintype T]

-- The conservative surrogate `L^CPI(θ) = Ê_t [r_t(θ) Â_t]`, the average over the batch; the
-- average over an empty batch is `0`.
noncomputable def conservativeSurrogate (π : Θ → S → A → ℝ) (θold : Θ) (s : T → S) (a : T → A)
    (adv : T → ℝ) (θ : Θ) : ℝ :=
  𝔼 t, ratio π θold s a t θ * adv t

/-- **Clipped surrogate objective of proximal policy optimization.** Let $T$ be a finite batch of
timesteps $t$, with states $s_t$, actions $a_t$ and real advantage estimates $\hat A_t$. For every
parameter $\theta$, in any set, every state $s$ and every action $a$, let $\pi_\theta(a \mid s)$ be
a real number, standing for the probability mass or the density of a policy, and let
$\theta_{\mathrm{old}}$ be a parameter and $\epsilon$ a real number. With the ratio
$r_t(\theta) = \pi_\theta(a_t \mid s_t) / \pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$, the clipped
surrogate objective is the function

$$L^{\mathrm{CLIP}}(\theta) = \hat{\mathbb{E}}_t\Bigl[\min\bigl(r_t(\theta)\, \hat A_t,\
  \mathrm{clip}(r_t(\theta), 1-\epsilon, 1+\epsilon)\, \hat A_t\bigr)\Bigr],$$

where $\mathrm{clip}(u, a, b) = \min(\max(u, a), b)$ and $\hat{\mathbb{E}}_t$ is the average over
the batch. A quotient by $0$ is $0$, and the average over an empty batch is $0$.

In Lean $\pi_\theta(a \mid s)$ is `π θ s a`, for `π : Θ → S → A → ℝ`, and the average is
`Finset.expect`.

Source claims: Schulman and coauthors write: "Let $r_t(\theta)$ denote the probability ratio
$r_t(\theta) = \frac{\pi_\theta(a_t \mid s_t)}{\pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)}$, so
$r(\theta_{\mathrm{old}}) = 1$." (Section 3, p. 3), "where epsilon is a hyperparameter, say,
$\epsilon = 0.2$." (Section 3, p. 3) and "Finally, we take the minimum of the clipped and unclipped
objective, so the final objective is a lower bound (i.e., a pessimistic bound) on the unclipped
objective. With this scheme, we only ignore the change in probability ratio when it would make the
objective improve, and we include it when it makes the objective worse. Note that
$L^{CLIP}(\theta) = L^{CPI}(\theta)$ to first order around $\theta_{\mathrm{old}}$ (i.e., where
$r = 1$), however, they become different as $\theta$ moves away from $\theta_{\mathrm{old}}$."
(Section 3, p. 3), where $L^{CPI}$ is the unclipped objective of equation (6). On the batch:
"Here, the expectation $\hat{\mathbb{E}}_t[\dots]$ indicates the empirical average over a finite
batch of samples, in an algorithm that alternates between sampling and optimization." (Section 2.1,
p. 2) and "Each iteration, each of $N$ (parallel) actors collect
$T$ timesteps of data. Then we construct the surrogate loss on these $NT$ timesteps of data, and
optimize it with minibatch SGD (or usually for better performance, Adam [KB14]), for $K$ epochs."
(Section 5, p. 5). The source is an unrefereed preprint.

Source: J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov, *Proximal Policy
Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017, Section 2.1 (the empirical average
$\hat{\mathbb{E}}_t$ over a finite batch), Section 3 (the ratio $r_t$ and equation (7)) and
Section 5. The source takes $\pi_\theta$ to be the probability mass or density of a policy and
$\epsilon$ a hyperparameter, and gives no value to a quotient by $0$ or to an average over an empty
batch; here $\pi_\theta(a \mid s)$ and $\epsilon$ are any real numbers. -/
noncomputable def clippedSurrogate (π : Θ → S → A → ℝ) (θold : Θ) (s : T → S) (a : T → A)
    (adv : T → ℝ) (ε : ℝ) (θ : Θ) : ℝ :=
  𝔼 t, clipTerm ε (ratio π θold s a t θ) (adv t)

-- Each term is at most `r_t(θ) Â_t`, so `L^CLIP(θ) ≤ L^CPI(θ)`: the clipped objective is a
-- lower bound on the unclipped one.
theorem clippedSurrogate_le_conservativeSurrogate (π : Θ → S → A → ℝ) (θold : Θ) (s : T → S)
    (a : T → A) (adv : T → ℝ) (ε : ℝ) (θ : Θ) :
    clippedSurrogate π θold s a adv ε θ ≤ conservativeSurrogate π θold s a adv θ :=
  Finset.expect_le_expect fun _ _ => clipTerm_le_mul ε _ _

-- For `ε ≥ 0`, the two surrogates agree at `θold` when every `π_θold(a_t | s_t)` is nonzero.
theorem clippedSurrogate_self {π : Θ → S → A → ℝ} {θold : Θ} {s : T → S} {a : T → A}
    (adv : T → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t, π θold (s t) (a t) ≠ 0) :
    clippedSurrogate π θold s a adv ε θold = conservativeSurrogate π θold s a adv θold := by
  refine Finset.expect_congr rfl fun t _ => ?_
  rw [ratio_self (h t)]
  exact clipTerm_of_mem_Icc (by linarith) (by linarith)

-- For `ε > 0`, if every `π_θold(a_t | s_t)` is nonzero and every `θ ↦ r_t(θ)` is continuous at
-- `θold`, the two surrogates agree on a neighbourhood of `θold`, where every ratio stays within
-- `(1 - ε, 1 + ε)`.
theorem clippedSurrogate_eventuallyEq {X : Type*} [TopologicalSpace X] {π : X → S → A → ℝ}
    {θold : X} {s : T → S} {a : T → A} (adv : T → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t, π θold (s t) (a t) ≠ 0) (hr : ∀ t, ContinuousAt (ratio π θold s a t) θold) :
    clippedSurrogate π θold s a adv ε =ᶠ[𝓝 θold] conservativeSurrogate π θold s a adv := by
  have hlo (t : T) : ∀ᶠ θ in 𝓝 θold, 1 - ε < ratio π θold s a t θ :=
    (hr t).eventually_const_lt (by rw [ratio_self (h t)]; linarith)
  have hhi (t : T) : ∀ᶠ θ in 𝓝 θold, ratio π θold s a t θ < 1 + ε :=
    (hr t).eventually_lt_const (by rw [ratio_self (h t)]; linarith)
  filter_upwards [eventually_all.2 hlo, eventually_all.2 hhi] with θ h₁ h₂
  exact Finset.expect_congr rfl fun t _ => clipTerm_of_mem_Icc (h₁ t).le (h₂ t).le

-- Hence, under the same hypotheses and in a real normed space, for every `D` one surrogate has
-- Fréchet derivative `D` at `θold` exactly when the other does; neither need be differentiable.
theorem hasFDerivAt_clippedSurrogate_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : E → S → A → ℝ} {θold : E} {s : T → S} {a : T → A} (adv : T → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t, π θold (s t) (a t) ≠ 0) (hr : ∀ t, ContinuousAt (ratio π θold s a t) θold)
    (D : E →L[ℝ] ℝ) :
    HasFDerivAt (clippedSurrogate π θold s a adv ε) D θold ↔
      HasFDerivAt (conservativeSurrogate π θold s a adv) D θold :=
  (clippedSurrogate_eventuallyEq adv hε h hr).hasFDerivAt_iff

end Surrogates

/-! ### Terms beyond the clipping range -/

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **PPO clipped terms are locally constant beyond the clipping range on the advantage's side.**
Let $E$ be a real normed space, such as $\mathbb{R}^d$, let `π θ s a` be a real function of
$\theta \in E$, standing for the probability mass or the density $\pi_\theta(a \mid s)$ of a
policy, and let $\theta_{\mathrm{old}} \in E$, $\epsilon \ge 0$, and $t$ a timestep of a batch,
with state $s_t$, action $a_t$ and real advantage estimate $\hat A_t$. Write
$r_t(\theta) = \pi_\theta(a_t \mid s_t) / \pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$, a quotient by
$0$ being $0$, and $\ell_t(\theta) = \min(r_t(\theta) \hat A_t, c_t(\theta) \hat A_t)$ with
$c_t(\theta) = \mathrm{clip}(r_t(\theta), 1-\epsilon, 1+\epsilon)$ and
$\mathrm{clip}(u, a, b) = \min(\max(u, a), b)$, the term of $t$ in the clipped surrogate
objective (`clippedSurrogate`). Suppose that $\theta \mapsto r_t(\theta)$ is continuous at a point
$\theta_0 \in E$, and that $r_t(\theta_0) < 1-\epsilon$ and $\hat A_t < 0$, or
$r_t(\theta_0) > 1+\epsilon$ and $\hat A_t > 0$. Then $\ell_t(\theta) = \ell_t(\theta_0)$ for every
$\theta$ in a neighbourhood of $\theta_0$, and $\ell_t$ is differentiable at $\theta_0$ with
derivative $0$.

Source: Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, Proceedings of the 35th
Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115, Section 4, which states
that the gradient of the term with respect to $\theta$ is zero under the clipping condition of
equations (7a) and (7b), whose inequalities on the ratio are not strict; the theorem here takes
$r_t(\theta_0)$ strictly outside the clipping range, as at an endpoint the term can have a kink. -/
theorem eventually_clipTerm_ratio_eq_and_hasFDerivAt {π : E → S → A → ℝ} {θold θ₀ : E}
    {s : T → S} {a : T → A} {adv : T → ℝ} {ε : ℝ} {t : T} (hε : 0 ≤ ε)
    (hr : ContinuousAt (ratio π θold s a t) θ₀)
    (h : ratio π θold s a t θ₀ < 1 - ε ∧ adv t < 0 ∨ 1 + ε < ratio π θold s a t θ₀ ∧ 0 < adv t) :
    (∀ᶠ θ in 𝓝 θ₀, clipTerm ε (ratio π θold s a t θ) (adv t) =
        clipTerm ε (ratio π θold s a t θ₀) (adv t)) ∧
      HasFDerivAt (fun θ => clipTerm ε (ratio π θold s a t θ) (adv t)) (0 : E →L[ℝ] ℝ) θ₀ := by
  have hev := eventually_clipTerm_eq hε hr h
  exact ⟨hev, (hasFDerivAt_const _ θ₀).congr_of_eventuallyEq hev⟩

end Derivative

-- Under the same hypotheses (`ε ≥ 0`, `θ ↦ r_t(θ)` continuous at `θ₀`, and `r_t(θ₀) < 1 - ε` with
-- `Â_t < 0` or `r_t(θ₀) > 1 + ε` with `Â_t > 0`), in a real Hilbert space such as `ℝ^d`
-- (`EuclideanSpace ℝ (Fin d)`), the term has gradient `0` at `θ₀`.
theorem hasGradientAt_clipTerm_ratio {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {π : F → S → A → ℝ} {θold θ₀ : F} {s : T → S} {a : T → A} {adv : T → ℝ}
    {ε : ℝ} {t : T} (hε : 0 ≤ ε) (hr : ContinuousAt (ratio π θold s a t) θ₀)
    (h : ratio π θold s a t θ₀ < 1 - ε ∧ adv t < 0 ∨ 1 + ε < ratio π θold s a t θ₀ ∧ 0 < adv t) :
    HasGradientAt (fun θ => clipTerm ε (ratio π θold s a t θ) (adv t)) 0 θ₀ :=
  (hasGradientAt_const θ₀ _).congr_of_eventuallyEq (eventually_clipTerm_eq hε hr h)

/-! ### Sampled actions -/

section Sampling

variable [MeasurableSpace S] [MeasurableSpace A]

/-- **Sampled PPO actions have positive old-policy mass or density almost surely.** Let $S$ and
$A$ be measurable spaces of states and actions, $\nu$ a measure on $A$ (such as the counting
measure on a finite set, or Lebesgue measure on $\mathbb{R}^m$), `π θ s a` a real function standing
for the probability mass or the density $\pi_\theta(a \mid s)$ of a policy, $\theta_{\mathrm{old}}$
a parameter such that $(s, b) \mapsto \pi_{\theta_{\mathrm{old}}}(b \mid s)$ is jointly
measurable, and $\kappa$ a kernel from $S$ to $A$ such that, for every state $s$, $\kappa(s)$ is
the measure with density $b \mapsto \max(\pi_{\theta_{\mathrm{old}}}(b \mid s), 0)$ with respect
to $\nu$. Let $P$ be a measure on a measurable space $\Omega$ and, for each $t$ of a countable set,
let $s_t : \Omega \to S$ and $a_t : \Omega \to A$ be measurable maps such that the image of $P$
under $\omega \mapsto (s_t(\omega), a_t(\omega))$ is the composition-product $\mu_t \otimes \kappa$
of a measure $\mu_t$ on $S$ with $\kappa$; when $P$ is a probability measure and $\kappa$ a Markov
kernel, this says that, given $s_t$, the action $a_t$ is drawn from
$\pi_{\theta_{\mathrm{old}}}(\cdot \mid s_t)$. Then for $P$-almost every $\omega$,
$\pi_{\theta_{\mathrm{old}}}(a_t(\omega) \mid s_t(\omega)) > 0$ for every $t$.

Source: Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, Proceedings of the 35th
Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115, Section 4, which samples
the actions as $a_t \sim \pi_{\theta_{\mathrm{old}}}(\cdot \mid s_t)$; the source does not state
this result. -/
theorem ae_forall_pos_of_map_eq_compProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Countable T] {π : Θ → S → A → ℝ} {θold : Θ} (hπ : Measurable (Function.uncurry (π θold)))
    {ν : Measure A} {κ : Kernel S A}
    (hκ : ∀ x, κ x = ν.withDensity fun b => ENNReal.ofReal (π θold x b))
    {μ : T → Measure S} {s : T → Ω → S} {a : T → Ω → A} (hs : ∀ t, Measurable (s t))
    (ha : ∀ t, Measurable (a t)) (hlaw : ∀ t, P.map (fun ω => (s t ω, a t ω)) = μ t ⊗ₘ κ) :
    ∀ᵐ ω ∂P, ∀ t, 0 < π θold (s t ω) (a t ω) := by
  refine ae_all_iff.2 fun t => ?_
  have hset : MeasurableSet {q : S × A | 0 < π θold q.1 q.2} :=
    measurableSet_lt measurable_const hπ
  -- A mass function or a density vanishes only on a null set of the measure it defines:
  -- `κ x`-almost every action `b` has `π_θold(b | x) > 0`.
  have hjoint : ∀ᵐ q ∂(μ t ⊗ₘ κ), 0 < π θold q.1 q.2 :=
    Measure.ae_compProd_of_ae_ae hset <| ae_of_all _ fun x => by
      rw [hκ x]
      exact (ae_withDensity_iff hπ.of_uncurry_left.ennreal_ofReal).2 <|
        ae_of_all _ fun _ hb => ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hb)
  rw [← hlaw t] at hjoint
  exact ae_of_ae_map ((hs t).prodMk (ha t)).aemeasurable hjoint

end Sampling

end Cslib.MachineLearning.PPO
