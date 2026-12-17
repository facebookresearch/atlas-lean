/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Order.Interval.Set.Basic

/-!
# The hinged unit beam released from rest

## i. Overview

The transverse vibrations of a beam of length `1` that is hinged at both ends and released from
rest in the initial shape `f`, in the form of the source: the displacement `y(x, t)` satisfies the
beam equation `a⁴ y_xxxx + y_tt = 0` for `0 < x < 1` and `t > 0`, the hinged end conditions
`y = y_xx = 0` at `x = 0` and `x = 1` for `t > 0`, and the initial conditions `y(x, 0) = f(x)` and
`y_t(x, 0) = 0` for `0 < x < 1`.

`HingedBeam.IsHingedBeamSolution a f y` states this problem for the function `y` of position and
time with derivatives that exist in the classical sense: it asks for the partial derivatives
`y_x, y_xx, y_xxx, y_xxxx, y_t, y_tt` as functions and for the corresponding `HasDerivAt` and
`HasDerivWithinAt` facts, never for a value of `deriv` or `iteratedDeriv` alone, which would also
be defined for a function that has no such derivative. Nothing beyond the source is assumed of `f`
or of `y`: there is no smoothness assumption on `f`, no assumption of joint continuity in space
and time at `t = 0` beyond the stated derivative conditions, and no extension of `y` to `t < 0`.

The one explicit family of solutions proved here is the sine mode
`y(x, t) = sin(kπx) cos(k²π²a²t)` with initial shape `sin(kπx)`. No solution formula for general `f`
is claimed, and neither uniqueness nor existence for a given `f`.

## ii. Key results

- `HingedBeam.IsHingedBeamSolution`: the initial-boundary value problem.
- `HingedBeam.isHingedBeamSolution_sinMode`: the `k`-th sine mode is a solution with initial shape
  `sin(kπx)`.
- `HingedBeam.IsHingedBeamSolution.curvature_eq`,
  `HingedBeam.IsHingedBeamSolution.beamEquation_eq`: the second derivative at the ends and the
  beam equation, read off from any function with the given derivatives that agrees with the
  solution.

## iii. Table of contents

- A. The initial-boundary value problem
- B. The sine modes
- C. The derivatives of a solution are determined

## iv. References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§5.2, (5.5), p. 282; hinged
  ends, p. 284)][lebl2026diffyqs]
-/

@[expose] public section

namespace HingedBeam

open Set

/-! ## A. The initial-boundary value problem -/

/-- **The hinged unit beam released from rest.** Let `a` be the constant of the beam equation
(the source takes `a > 0`), `f` the initial shape and `y x t` the transverse displacement at
position `x ∈ [0, 1]` and time `t ≥ 0`. The displacement `y` solves the problem
`a⁴ y_xxxx + y_tt = 0` for `0 < x < 1` and `t > 0`; `y(0, t) = y_xx(0, t) = 0` and
`y(1, t) = y_xx(1, t) = 0` for `t > 0`; `y(x, 0) = f(x)` and `y_t(x, 0) = 0` for `0 < x < 1`,
when there are functions `y_x, y_xx, y_xxx, y_xxxx, y_t, y_tt` of position and time such that:

* for every time `t > 0`, `y_x(·, t)` is the derivative of `y(·, t)` and `y_xx(·, t)` that of
  `y_x(·, t)` at every position of `[0, 1]`, taken within `[0, 1]` so as to be one-sided at the
  ends, where the hinged condition needs `y_xx`; and `y_xxx(·, t)` and `y_xxxx(·, t)` are the
  derivatives of `y_xx(·, t)` and `y_xxx(·, t)` at every position of `(0, 1)`;
* for every position `x ∈ (0, 1)` and every time `t > 0`, `y_t(x, ·)` is the derivative of
  `y(x, ·)` and `y_tt(x, ·)` that of `y_t(x, ·)` at `t`;
* the beam equation `a⁴ y_xxxx + y_tt = 0` holds there, and `y` and `y_xx` vanish at the positions
  `0` and `1` at every time `t > 0`;
* for `0 < x < 1`, `y(x, 0) = f(x)` and the derivative of `y(x, ·)` at time `0`, taken within
  `[0, ∞)`, is `0`.

The values of `y` and of the derivatives outside these sets play no role. Derivatives within a set
are the usual ones on an interval, one-sided at an endpoint that belongs to it.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§5.2, (5.5), p. 282; hinged ends, p. 284)][lebl2026diffyqs]. The source writes the problem with
partial derivatives without saying in which sense they exist; the sense used here is stated
above. -/
def IsHingedBeamSolution (a : ℝ) (f : ℝ → ℝ) (y : ℝ → ℝ → ℝ) : Prop :=
  ∃ yx yxx yxxx yxxxx yt ytt : ℝ → ℝ → ℝ,
    (∀ t, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => y s t) (yx x t) (Icc 0 1) x) ∧
    (∀ t, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => yx s t) (yxx x t) (Icc 0 1) x) ∧
    (∀ t, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => yxx s t) (yxxx x t) x) ∧
    (∀ t, 0 < t → ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => yxxx s t) (yxxxx x t) x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, ∀ t, 0 < t → HasDerivAt (fun s => y x s) (yt x t) t) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, ∀ t, 0 < t → HasDerivAt (fun s => yt x s) (ytt x t) t) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, ∀ t, 0 < t → a ^ 4 * yxxxx x t + ytt x t = 0) ∧
    (∀ t, 0 < t → y 0 t = 0 ∧ yxx 0 t = 0 ∧ y 1 t = 0 ∧ yxx 1 t = 0) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      y x 0 = f x ∧ HasDerivWithinAt (fun s => y x s) 0 (Ici 0) 0)

/-! ## B. The sine modes -/

/-- The derivative of `u ↦ sin (c * u)`. -/
private lemma hasDerivAt_sin_mul (c s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (c * u)) (c * Real.cos (c * s)) s := by
  have h : HasDerivAt (fun u : ℝ => c * u) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  exact h.sin.congr_deriv (mul_comm _ _)

/-- The derivative of `u ↦ cos (c * u)`. -/
private lemma hasDerivAt_cos_mul (c s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (c * u)) (-(c * Real.sin (c * s))) s := by
  have h : HasDerivAt (fun u : ℝ => c * u) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  exact h.cos.congr_deriv (by ring)

/-- **The sine modes of the hinged unit beam.** For every `a` and natural number `k`, the function
`y(x, t) = sin(kπx) cos(k²π²a²t)` solves the hinged unit beam problem with initial shape
`x ↦ sin(kπx)`: `y_xxxx = (kπ)⁴ y` and `y_tt = -(k²π²a²)² y`, so that `a⁴ y_xxxx + y_tt = 0`;
`y` and `y_xx = -(kπ)² y` vanish at `x = 0, 1`; and `y_t(x, 0) = 0`. For `k = 0` this is the zero
solution with initial shape `0`; the modes of the source are those with `k ≥ 1`. Only these modes
are claimed, not a solution for a general initial shape.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§5.2, pp. 283–284)][lebl2026diffyqs] gives the separated modes `X_n(x) T_n(t) =
sin(nπx) cos(n²π²a²t)` for `n ≥ 1`, which satisfy the equation and all the homogeneous conditions
of (5.5) and have `T_n(0) = 1`. The formal proof, which checks every clause of
`IsHingedBeamSolution` for them including the existence of the derivatives, is derived here. -/
lemma isHingedBeamSolution_sinMode (a : ℝ) (k : ℕ) :
    IsHingedBeamSolution a (fun x => Real.sin (k * Real.pi * x))
      (fun x t => Real.sin (k * Real.pi * x) * Real.cos (k ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) := by
  set c : ℝ := k * Real.pi with hc
  set ω : ℝ := k ^ 2 * Real.pi ^ 2 * a ^ 2 with hω
  have hcω : c ^ 2 * a ^ 2 = ω := by rw [hc, hω]; ring
  refine ⟨fun x t => c * Real.cos (c * x) * Real.cos (ω * t),
    fun x t => -(c ^ 2) * Real.sin (c * x) * Real.cos (ω * t),
    fun x t => -(c ^ 3) * Real.cos (c * x) * Real.cos (ω * t),
    fun x t => c ^ 4 * Real.sin (c * x) * Real.cos (ω * t),
    fun x t => -(ω * Real.sin (c * x)) * Real.sin (ω * t),
    fun x t => -(ω ^ 2 * Real.sin (c * x) * Real.cos (ω * t)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ x _
    exact (((hasDerivAt_sin_mul c x).mul_const (Real.cos (ω * t))).congr_deriv rfl
      ).hasDerivWithinAt
  · intro t _ x _
    refine (((((hasDerivAt_cos_mul c x).const_mul c).mul_const (Real.cos (ω * t)))
      ).congr_deriv ?_).hasDerivWithinAt
    ring
  · intro t _ x _
    refine ((((hasDerivAt_sin_mul c x).const_mul (-(c ^ 2))).mul_const
      (Real.cos (ω * t))).congr_deriv ?_)
    ring
  · intro t _ x _
    refine ((((hasDerivAt_cos_mul c x).const_mul (-(c ^ 3))).mul_const
      (Real.cos (ω * t))).congr_deriv ?_)
    ring
  · intro x _ t _
    refine (((hasDerivAt_cos_mul ω t).const_mul (Real.sin (c * x))).congr_deriv ?_)
    ring
  · intro x _ t _
    refine ((((hasDerivAt_sin_mul ω t).const_mul (-(ω * Real.sin (c * x)))).congr_deriv ?_))
    ring
  · intro x _ t _
    have : a ^ 4 * c ^ 4 = ω ^ 2 := by rw [← hcω]; ring
    linear_combination (Real.sin (c * x) * Real.cos (ω * t)) * this
  · intro t _
    have h1 : Real.sin c = 0 := Real.sin_nat_mul_pi k
    simp [h1]
  · intro x _
    refine ⟨by simp, ?_⟩
    refine (((hasDerivAt_cos_mul ω 0).const_mul (Real.sin (c * x))).congr_deriv ?_
      ).hasDerivWithinAt
    simp

/-! ## C. The derivatives of a solution are determined -/

/-- **The second derivative at the ends.** Let `y` solve the hinged unit beam problem and `t > 0`.
If `y(·, t)` agrees on `[0, 1]` with a function `g` that has derivative `g₁` and second derivative
`g₂` everywhere, then `g₂` vanishes at `0` and at `1`. The solution's own `y_x(·, t)` and
`y_xx(·, t)` are `g₁` and `g₂` on `[0, 1]`, because derivatives within `[0, 1]` are unique. -/
lemma IsHingedBeamSolution.curvature_eq {a : ℝ} {f : ℝ → ℝ} {y : ℝ → ℝ → ℝ}
    (h : IsHingedBeamSolution a f y) {t : ℝ} (ht : 0 < t) {g g₁ g₂ : ℝ → ℝ}
    (hy : ∀ x ∈ Icc (0 : ℝ) 1, y x t = g x)
    (h₁ : ∀ x, HasDerivAt g (g₁ x) x) (h₂ : ∀ x, HasDerivAt g₁ (g₂ x) x) :
    g₂ 0 = 0 ∧ g₂ 1 = 0 := by
  obtain ⟨yx, yxx, yxxx, yxxxx, yt, ytt, hx1, hx2, -, -, -, -, -, hbc, -⟩ := h
  have e1 : ∀ x ∈ Icc (0 : ℝ) 1, yx x t = g₁ x := fun x hx =>
    (uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ (hx1 t ht x hx)
      (((h₁ x).hasDerivWithinAt).congr (fun s hs => hy s hs) (hy x hx))
  have e2 : ∀ x ∈ Icc (0 : ℝ) 1, yxx x t = g₂ x := fun x hx =>
    (uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ (hx2 t ht x hx)
      (((h₂ x).hasDerivWithinAt).congr (fun s hs => e1 s hs) (e1 x hx))
  obtain ⟨-, h0, -, h1⟩ := hbc t ht
  exact ⟨by rw [← e2 0 ⟨le_rfl, zero_le_one⟩]; exact h0,
    by rw [← e2 1 ⟨zero_le_one, le_rfl⟩]; exact h1⟩

/-- **The beam equation at a position of `(0, 1)`.** Let `y` solve the hinged unit beam problem,
`t > 0` and `0 < x < 1`. Suppose `y(·, t)` agrees on `[0, 1]` with a function `g` that has
derivatives `g₁, g₂, g₃, g₄` of the first four orders everywhere, and `y(x, ·)` agrees on
`(0, ∞)` with a function `u` that has derivatives `u₁, u₂` of the first two orders everywhere.
Then `a ^ 4 * g₄ x + u₂ t = 0`. -/
lemma IsHingedBeamSolution.beamEquation_eq {a : ℝ} {f : ℝ → ℝ} {y : ℝ → ℝ → ℝ}
    (h : IsHingedBeamSolution a f y) {t : ℝ} (ht : 0 < t) {g g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (hy : ∀ x ∈ Icc (0 : ℝ) 1, y x t = g x)
    (h₁ : ∀ x, HasDerivAt g (g₁ x) x) (h₂ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (h₃ : ∀ x, HasDerivAt g₂ (g₃ x) x) (h₄ : ∀ x, HasDerivAt g₃ (g₄ x) x)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {u u₁ u₂ : ℝ → ℝ}
    (hu : ∀ s, 0 < s → y x s = u s) (hu₁ : ∀ s, HasDerivAt u (u₁ s) s)
    (hu₂ : ∀ s, HasDerivAt u₁ (u₂ s) s) :
    a ^ 4 * g₄ x + u₂ t = 0 := by
  obtain ⟨yx, yxx, yxxx, yxxxx, yt, ytt, hx1, hx2, hx3, hx4, ht1, ht2, hpde, -, -⟩ := h
  have e1 : ∀ x ∈ Icc (0 : ℝ) 1, yx x t = g₁ x := fun x hx =>
    (uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ (hx1 t ht x hx)
      (((h₁ x).hasDerivWithinAt).congr (fun s hs => hy s hs) (hy x hx))
  have e2 : ∀ x ∈ Icc (0 : ℝ) 1, yxx x t = g₂ x := fun x hx =>
    (uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ (hx2 t ht x hx)
      (((h₂ x).hasDerivWithinAt).congr (fun s hs => e1 s hs) (e1 x hx))
  have e3 : ∀ z ∈ Ioo (0 : ℝ) 1, yxxx z t = g₃ z := fun z hz =>
    (hx3 t ht z hz).unique ((h₃ z).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2)
        (fun s hs => e2 s (Ioo_subset_Icc_self hs))))
  have e4 : ∀ z ∈ Ioo (0 : ℝ) 1, yxxxx z t = g₄ z := fun z hz =>
    (hx4 t ht z hz).unique ((h₄ z).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2) (fun s hs => e3 s hs)))
  have f1 : ∀ s, 0 < s → yt x s = u₁ s := fun s hs =>
    (ht1 x hx s hs).unique ((hu₁ s).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) (fun r hr => hu r hr)))
  have f2 : ytt x t = u₂ t :=
    (ht2 x hx t ht).unique ((hu₂ t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) (fun r hr => f1 r hr)))
  have key := hpde x hx t ht
  rwa [e4 x hx, f2] at key

end HingedBeam
