/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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

Both notions are relative to forward solutions, which are defined for all `t ≥ 0` (Khalil's remark
after Definition 4.1): they do not assert that such solutions exist, and they say nothing about
solutions that blow up in finite time. When every initial state near `x⋆` has a forward solution,
they agree with Khalil's definitions.

## Main results

* `IsLocallyExponentiallyStable.isLyapunovStable`: local exponential stability implies Lyapunov
  stability.
* `not_isLyapunovStable_of_escape`: an escaping family of forward solutions starting arbitrarily
  close to `x⋆` makes `x⋆` unstable.
* `mul_exp_le_of_hasDerivAt`: if `u(0) > 0` and `u' ≥ k u` wherever `u > 0`, then
  `u(t) ≥ u(0) e^{k t}` for `t ≥ 0`.
* `not_isLyapunovStable_of_growth`: on `ℝ^ι`, a point is unstable when, near it, one coordinate
  grows at least at a fixed positive rate wherever it is positive, and forward solutions start
  arbitrarily close to the point with that coordinate positive.
* `not_isLyapunovStable_of_signed_growth`: the same for the signed distance `σ (y i - x⋆ i)` of a
  coordinate from that of `x⋆`, with `σ = ±1`.
* `IsLocallyExponentiallyStable.of_continuousLinearEquiv`: local exponential stability transfers
  along a continuous linear change of coordinates.

Lyapunov's indirect method in this form is
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`: for
`f : ℝⁿ → ℝⁿ` with a Hurwitz Jacobian at an equilibrium `x⋆`, its conclusion is
`IsLocallyExponentiallyStable f x⋆` unfolded.

## References

* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §3.4, Lemma 3.4 (p. 102),
  §4.1, Definition 4.1 (p. 112), and §4.5, Definition 4.5 and Eq. (4.21) (p. 150).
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

The condition is relative to forward solutions, which are defined on all of `[0, ∞)`; it says
nothing about solutions that blow up in finite time. When every initial state near `xs` has a
forward solution, it agrees with Khalil's definition.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1
(p. 112), with the equilibrium shifted from the origin to `xs`. -/
def IsLyapunovStable (f : E → E) (xs : E) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x : ℝ → E, IsForwardSolution f x → ‖x 0 - xs‖ < r →
    ∀ t, 0 ≤ t → ‖x t - xs‖ < ε

/-- **Local exponential stability of a point.** There are `r, C, α > 0` such that every
forward solution `x` of `x' = f(x)` with `‖x 0 - xs‖ < r` satisfies
`‖x t - xs‖ ≤ C * exp (-(α * t)) * ‖x 0 - xs‖` for all `t ≥ 0`.

The condition is relative to forward solutions, which are defined on all of `[0, ∞)`; it says
nothing about solutions that blow up in finite time. When every initial state near `xs` has a
forward solution, it agrees with Khalil's definition.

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

/-- **Instability from a growing coordinate.** Let `f : ℝ^ι → ℝ^ι` (sup norm), `xs : ℝ^ι`, `i` a
coordinate and `ρ, c > 0`. Suppose that `c * y i ≤ f y i` for every `y` with `‖y - xs‖ < ρ` and
`0 < y i`, and that for every `r > 0` some forward solution `x` of `x' = f(x)` has
`‖x 0 - xs‖ < r` and `0 < x 0 i`. Then `xs` is not Lyapunov stable: while such a solution stays
within `ρ` of `xs`, its `i`-th coordinate is at least `x 0 i * exp (c * t)`, so it leaves that
ball.

Source: derived here, from `mul_exp_le_of_hasDerivAt` and `not_isLyapunovStable_of_escape`. -/
theorem not_isLyapunovStable_of_growth {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ι → ℝ}
    {xs : ι → ℝ} {i : ι} {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hgrow : ∀ y, ‖y - xs‖ < ρ → 0 < y i → c * y i ≤ f y i)
    (hsol : ∀ r > 0, ∃ x : ℝ → ι → ℝ, IsForwardSolution f x ∧ ‖x 0 - xs‖ < r ∧ 0 < x 0 i) :
    ¬ IsLyapunovStable f xs := by
  refine not_isLyapunovStable_of_escape hρ fun r hr => ?_
  obtain ⟨x, hx, hx0, hpos⟩ := hsol r hr
  refine ⟨x, hx, hx0, ?_⟩
  by_contra! hstay
  have hbound (t : ℝ) (ht : 0 ≤ t) : x t i < xs i + ρ := by
    have h1 := norm_le_pi_norm (x t - xs) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    linarith [le_abs_self (x t i - xs i), hstay t ht]
  have hlim : Tendsto (fun T => x 0 i * Real.exp (c * T)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop hpos
  obtain ⟨T, hT0, hT⟩ := ((eventually_ge_atTop 0).and (hlim.eventually_ge_atTop (xs i + ρ))).exists
  have hgrowth := mul_exp_le_of_hasDerivAt (u := fun s => x s i) (u' := fun s => f (x s) i)
    (fun t ht => hasDerivAt_pi.1 (hx t ht) i) hpos (fun t ht hp => hgrow (x t) (hstay t ht) hp)
    hT0
  linarith [hbound T hT0]

/-- **Instability from a coordinate moving away.** Let `f : ℝ^ι → ℝ^ι` (sup norm), `xs : ℝ^ι`, `i`
a coordinate, `σ = ±1` and `ρ, c > 0`. Suppose that `c σ (y i - xs i) ≤ σ f(y) i` for every `y`
with `‖y - xs‖ < ρ` and `0 < σ (y i - xs i)`, and that for every `r > 0` some forward solution `x`
of `x' = f(x)` has `‖x 0 - xs‖ < r` and `0 < σ (x 0 i - xs i)`. Then `xs` is not Lyapunov stable.

Source: derived here. -/
theorem not_isLyapunovStable_of_signed_growth {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ι → ℝ}
    {xs : ι → ℝ} {i : ι} {σ ρ c : ℝ} (hσ : |σ| = 1) (hρ : 0 < ρ) (hc : 0 < c)
    (hgrow : ∀ y, ‖y - xs‖ < ρ → 0 < σ * (y i - xs i) → c * (σ * (y i - xs i)) ≤ σ * f y i)
    (hsol : ∀ r > 0, ∃ x : ℝ → ι → ℝ, IsForwardSolution f x ∧ ‖x 0 - xs‖ < r ∧
      0 < σ * (x 0 i - xs i)) :
    ¬ IsLyapunovStable f xs := by
  refine not_isLyapunovStable_of_escape hρ fun r hr => ?_
  obtain ⟨x, hx, hx0, hpos⟩ := hsol r hr
  refine ⟨x, hx, hx0, ?_⟩
  by_contra! hstay
  have hbound (t : ℝ) (ht : 0 ≤ t) : σ * (x t i - xs i) < ρ := by
    have h1 := norm_le_pi_norm (x t - xs) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    calc σ * (x t i - xs i) ≤ |σ * (x t i - xs i)| := le_abs_self _
      _ = |x t i - xs i| := by rw [abs_mul, hσ, one_mul]
      _ ≤ ‖x t - xs‖ := h1
      _ < ρ := hstay t ht
  have hlim : Tendsto (fun T => σ * (x 0 i - xs i) * Real.exp (c * T)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop hpos
  obtain ⟨T, hT0, hT⟩ := ((eventually_ge_atTop 0).and (hlim.eventually_ge_atTop ρ)).exists
  have hgrowth := mul_exp_le_of_hasDerivAt (u := fun s => σ * (x s i - xs i))
    (u' := fun s => σ * f (x s) i)
    (fun t ht => ((hasDerivAt_pi.1 (hx t ht) i).sub_const (xs i)).const_mul σ) hpos
    (fun t ht hp => hgrow (x t) (hstay t ht) hp) hT0
  linarith [hbound T hT0]

/-- **Local exponential stability under a linear change of coordinates.** Let `e : E ≃L[ℝ] F` be a
continuous linear equivalence, `f : F → F` and `xs : F`. If the field `x ↦ e⁻¹ (f (e x))` on `E`
is locally exponentially stable at `e⁻¹ xs`, then `f` is locally exponentially stable at `xs`.

Source: derived here: if `x` solves `x' = f(x)`, then `t ↦ e⁻¹ (x t)` solves the transported
equation, and `e` and `e⁻¹` stretch distances by at most `‖e‖` and `‖e⁻¹‖`. -/
theorem IsLocallyExponentiallyStable.of_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {f : F → F} {xs : F}
    (h : IsLocallyExponentiallyStable (fun x => e.symm (f (e x))) (e.symm xs)) :
    IsLocallyExponentiallyStable f xs := by
  obtain ⟨r, C, α, hr, hC, hα, hdec⟩ := h
  set a := ‖(e : E →L[ℝ] F)‖
  set b := ‖(e.symm : F →L[ℝ] E)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨r / (b + 1), (a + 1) * C * (b + 1), α, by positivity, by positivity, hα,
    fun x hx hx0 t ht => ?_⟩
  have hw : IsForwardSolution (fun y => e.symm (f (e y))) (fun s => e.symm (x s)) := by
    intro s hs
    have := (e.symm : F →L[ℝ] E).hasFDerivAt.comp_hasDerivAt s (hx s hs)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at this ⊢
    exact this
  have hsub (s : ℝ) : e.symm (x s) - e.symm xs = e.symm (x s - xs) := (map_sub e.symm _ _).symm
  have hle0 : ‖e.symm (x 0) - e.symm xs‖ ≤ b * ‖x 0 - xs‖ := by
    rw [hsub]
    exact (e.symm : F →L[ℝ] E).le_opNorm _
  have hw0 : ‖e.symm (x 0) - e.symm xs‖ < r := by
    have h1 : b * ‖x 0 - xs‖ ≤ b * (r / (b + 1)) := mul_le_mul_of_nonneg_left hx0.le hb
    have h2 : b * (r / (b + 1)) < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hdt := hdec _ hw hw0 t ht
  have hxt : ‖x t - xs‖ ≤ a * ‖e.symm (x t) - e.symm xs‖ := by
    calc ‖x t - xs‖ = ‖e (e.symm (x t) - e.symm xs)‖ := by simp
      _ ≤ a * ‖e.symm (x t) - e.symm xs‖ := (e : E →L[ℝ] F).le_opNorm _
  have hexp : 0 ≤ Real.exp (-(α * t)) := (Real.exp_pos _).le
  calc ‖x t - xs‖ ≤ a * (C * Real.exp (-(α * t)) * ‖e.symm (x 0) - e.symm xs‖) :=
        hxt.trans (mul_le_mul_of_nonneg_left hdt ha)
    _ ≤ a * (C * Real.exp (-(α * t)) * (b * ‖x 0 - xs‖)) := by gcongr
    _ ≤ (a + 1) * C * (b + 1) * Real.exp (-(α * t)) * ‖x 0 - xs‖ := by
      have hn : 0 ≤ ‖x 0 - xs‖ := norm_nonneg _
      have hCe : 0 ≤ C * Real.exp (-(α * t)) := by positivity
      nlinarith [mul_nonneg hCe hn, mul_nonneg (mul_nonneg hCe hn) hb,
        mul_nonneg (mul_nonneg hCe hn) ha, mul_nonneg (mul_nonneg (mul_nonneg hCe hn) ha) hb]

end MathlibExt.Analysis.ODE
