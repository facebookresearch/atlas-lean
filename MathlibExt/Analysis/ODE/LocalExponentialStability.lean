/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.LinearizedStability

/-!
# Lyapunov and local exponential stability of equilibria

For an autonomous ODE `x' = f(x)` on a normed space, this file fixes the solution notion and
the two stability notions of Khalil, *Nonlinear Systems*, Definitions 4.1 and 4.5, and proves
the elementary links between them.

* `IsForwardSolution f x`: `x` solves `x' = f(x)` at every time `t ≥ 0` (two-sided derivative,
  so the curve is defined near `0` too).
* `IsLyapunovStable f x⋆`: for every `ε > 0` there is `r > 0` such that every forward solution
  with `‖x(0) - x⋆‖ < r` satisfies `‖x(t) - x⋆‖ < ε` for all `t ≥ 0`. An equilibrium is
  *unstable* if it is not Lyapunov stable.
* `IsLocallyExponentiallyStable f x⋆`: there are `r, C, α > 0` such that every forward solution
  with `‖x(0) - x⋆‖ < r` satisfies `‖x(t) - x⋆‖ ≤ C e^{-α t} ‖x(0) - x⋆‖` for all `t ≥ 0`.

As in Khalil's remark after Definition 4.1, both notions quantify over solutions defined for all
`t ≥ 0`; they do not assert that such solutions exist.

## Main results

* `IsLocallyExponentiallyStable.isLyapunovStable`: local exponential stability implies Lyapunov
  stability.
* `not_isLyapunovStable_of_escape`: an escaping family of forward solutions starting arbitrarily
  close to `x⋆` makes `x⋆` unstable.
* `isLocallyExponentiallyStable_of_hasFDerivAt`: an equilibrium of `f : ℝⁿ → ℝⁿ` whose Jacobian
  is Hurwitz is locally exponentially stable (Lyapunov's indirect method, from
  `MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`).
* `mul_exp_le_of_hasDerivAt`: if `u(0) > 0` and `u' ≥ k u` wherever `u > 0`, then
  `u(t) ≥ u(0) e^{k t}` for `t ≥ 0`.

## References

* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §3.4, Lemma 3.4 (p. 102),
  §4.1, Definition 4.1 (p. 112), §4.3, Theorem 4.7, and §4.5, Definition 4.5 and Eq. (4.21)
  (p. 150).
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Forward solution of an autonomous ODE.** `x` solves `x' = f(x)` at every time `t ≥ 0`:
`HasDerivAt x (f (x t)) t` for all `t ≥ 0`. The derivative is two-sided, also at `t = 0`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Eq. (4.1) and
the remark after Definition 4.1 (p. 113) that solutions are defined for all `t ≥ 0`. -/
def IsForwardSolution (f : E → E) (x : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t

/-- **Lyapunov stability of a point.** For every `ε > 0` there is `r > 0` such that every
forward solution `x` of `x' = f(x)` with `‖x 0 - xs‖ < r` satisfies `‖x t - xs‖ < ε` for all
`t ≥ 0`. A point is *unstable* when this fails.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1
(p. 112), with the equilibrium shifted from the origin to `xs`. -/
def IsLyapunovStable (f : E → E) (xs : E) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x : ℝ → E, IsForwardSolution f x → ‖x 0 - xs‖ < r →
    ∀ t, 0 ≤ t → ‖x t - xs‖ < ε

/-- **Local exponential stability of a point.** There are `r, C, α > 0` such that every
forward solution `x` of `x' = f(x)` with `‖x 0 - xs‖ < r` satisfies
`‖x t - xs‖ ≤ C * exp (-(α * t)) * ‖x 0 - xs‖` for all `t ≥ 0`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.5, Definition 4.5,
Eq. (4.21) (p. 150), for an autonomous system with initial time `0` and the equilibrium shifted
to `xs`. -/
def IsLocallyExponentiallyStable (f : E → E) (xs : E) : Prop :=
  ∃ r C α : ℝ, 0 < r ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → E, IsForwardSolution f x →
    ‖x 0 - xs‖ < r → ∀ t, 0 ≤ t → ‖x t - xs‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - xs‖

/-- **Local exponential stability implies Lyapunov stability.** If `xs` is locally
exponentially stable for `x' = f(x)`, then it is Lyapunov stable.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.5, the remark
before Definition 4.5 (p. 150) that exponential stability is a special case of uniform
asymptotic stability. -/
theorem IsLocallyExponentiallyStable.isLyapunovStable {f : E → E} {xs : E}
    (h : IsLocallyExponentiallyStable f xs) : IsLyapunovStable f xs := by
  obtain ⟨r, C, α, hr, hC, hα, hdec⟩ := h
  intro ε hε
  refine ⟨min r (ε / (C + 1)), lt_min hr (by positivity), fun x hx hx0 t ht => ?_⟩
  have h1 := hdec x hx (lt_of_lt_of_le hx0 (min_le_left _ _)) t ht
  have h2 : ‖x 0 - xs‖ < ε / (C + 1) := lt_of_lt_of_le hx0 (min_le_right _ _)
  have he : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hn : 0 ≤ ‖x 0 - xs‖ := norm_nonneg _
  have h3 : C * Real.exp (-(α * t)) * ‖x 0 - xs‖ ≤ C * ‖x 0 - xs‖ := by
    have := mul_le_mul_of_nonneg_left he hC.le
    nlinarith
  have h4 : C * ‖x 0 - xs‖ < ε := by
    rw [lt_div_iff₀ (by linarith)] at h2
    nlinarith
  linarith

/-- **Escaping solutions make a point unstable.** Let `ε > 0`. If for every `r > 0` some forward
solution `x` of `x' = f(x)` starts with `‖x 0 - xs‖ < r` and reaches `ε ≤ ‖x t - xs‖` at some
time `t ≥ 0`, then `xs` is not Lyapunov stable.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1
(p. 112), negated. -/
theorem not_isLyapunovStable_of_escape {f : E → E} {xs : E} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ r > 0, ∃ x : ℝ → E, IsForwardSolution f x ∧ ‖x 0 - xs‖ < r ∧
      ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - xs‖) :
    ¬ IsLyapunovStable f xs := by
  intro hs
  obtain ⟨r, hr, hstab⟩ := hs ε hε
  obtain ⟨x, hx, hx0, t, ht, hesc⟩ := h r hr
  exact absurd (hstab x hx hx0 t ht) (not_lt.2 hesc)

/-- **Lyapunov's indirect method, local exponential stability form.** Let `f : ℝⁿ → ℝⁿ` vanish
at `xs` and be Fréchet differentiable there with Jacobian matrix `A`. If `A` is Hurwitz, then
`xs` is locally exponentially stable for `x' = f(x)` (in the sup norm).

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3, Theorem 4.7,
here only assuming differentiability at `xs` and quantifying over forward solutions, as in
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`. -/
theorem isLocallyExponentiallyStable_of_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ι → ℝ} {xs : ι → ℝ} {A : Matrix ι ι ℝ} (hf : f xs = 0)
    (hfA : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) xs)
    (hA : A.IsHurwitz) : IsLocallyExponentiallyStable f xs := by
  obtain ⟨r, C, α, hr, hC, hα, h⟩ :=
    LinearizedStability.globalSolution_decay_of_hasFDerivAt hf hfA hA
  exact ⟨r, C, α, hr, hC, hα, fun x hx => h x hx⟩

/-- **Exponential lower bound from a one-sided growth condition.** Let `u` have derivative
`u' t` at every `t ≥ 0`, with `0 < u 0`. If `k * u t ≤ u' t` at every `t ≥ 0` with `0 < u t`,
then `u 0 * exp (k * t) ≤ u t` for every `t ≥ 0`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §3.4, Lemma 3.4
(Comparison Lemma, p. 102), applied to `-u` and the barrier `c e^{k' t}` with `c < u 0`,
`k' < k`. -/
theorem mul_exp_le_of_hasDerivAt {u u' : ℝ → ℝ} {k : ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t) (h0 : 0 < u 0)
    (hk : ∀ t, 0 ≤ t → 0 < u t → k * u t ≤ u' t) {t : ℝ} (ht : 0 ≤ t) :
    u 0 * Real.exp (k * t) ≤ u t := by
  have key : ∀ c k' : ℝ, 0 < c → c < u 0 → k' < k → c * Real.exp (k' * t) ≤ u t := by
    intro c k' hc hcu hk'
    have hB (s : ℝ) : HasDerivAt (fun s => -(c * Real.exp (k' * s)))
        (-(c * (Real.exp (k' * s) * k'))) s :=
      ((((hasDerivAt_id' s).const_mul k').exp).const_mul c).neg.congr_deriv (by ring)
    have h := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => -u s)
      (f' := fun s => -u' s) (a := 0) (b := t)
      (fun s hs => (hu s hs.1).neg.continuousAt.continuousWithinAt)
      (fun s hs => (hu s hs.1).neg.hasDerivWithinAt)
      (B := fun s => -(c * Real.exp (k' * s))) (B' := fun s => -(c * (Real.exp (k' * s) * k')))
      (by simp only [mul_zero, Real.exp_zero, mul_one]; linarith)
      (fun s _ => (hB s).continuousAt.continuousWithinAt)
      (fun s _ => (hB s).hasDerivWithinAt)
      (fun s hs heq => by
        have hus : u s = c * Real.exp (k' * s) := by simpa using heq
        have hpos : 0 < u s := by rw [hus]; positivity
        have h1 := hk s hs.1 hpos
        have h2 : k' * u s < k * u s := by nlinarith
        have h3 : c * (Real.exp (k' * s) * k') = k' * u s := by rw [hus]; ring
        change -u' s < -(c * (Real.exp (k' * s) * k'))
        linarith)
      ⟨ht, le_rfl⟩
    change -u t ≤ -(c * Real.exp (k' * t)) at h
    linarith
  by_contra hlt
  push Not at hlt
  have hcont : Continuous fun s : ℝ => (u 0 - s) * Real.exp ((k - s) * t) := by fun_prop
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), u t < (u 0 - s) * Real.exp ((k - s) * t) := by
    have := hcont.tendsto 0
    simp only [sub_zero] at this
    exact this.eventually (lt_mem_nhds hlt)
  obtain ⟨s, hs, hs0⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioo_mem_nhdsGT h0)).exists
  have := key (u 0 - s) (k - s) (by linarith [hs0.2]) (by linarith [hs0.1]) (by linarith [hs0.1])
  linarith

end MathlibExt.Analysis.ODE
