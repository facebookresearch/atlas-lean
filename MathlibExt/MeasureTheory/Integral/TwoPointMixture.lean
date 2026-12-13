/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-point mixtures and the signs of two means

Let `f g : α → ℝ` and let `s` be a set. Call a mixture `ρ δ_x + (1 - ρ) δ_y` of two points of `s`
*bad* when it gives both `f` and `g` a negative mean. This file shows that if no two-point mixture
is bad, then no probability measure carried by `s` is bad: two-point mixtures suffice to test
whether some mixture lowers both means.

## Main results

* `exists_mixture_nonneg_of_twoPoint`: if no two-point mixture is bad, one combination
  `θ f + (1 - θ) g` with `θ ∈ [0, 1]` is nonnegative on `s`.
* `integral_nonneg_of_twoPoint`: if no two-point mixture is bad, then every probability measure
  `ν` carried by `s` with `g` integrable and `∫ f dν < 0` has `∫ g dν ≥ 0`.

## Implementation notes

The combination is a separating line through the origin in the plane of the values `(f, g)`. Its
slope `θ` is the supremum of the lower bounds that the points with `g < 0` impose on it; two-point
mixtures show that these never exceed the upper bounds that the points with `f < 0` impose. The
mixture weight in that step is explicit, so no minimax theorem is needed.

## References

* I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity
  Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146,
  Proposition 3 and its proof in Appendix C (for continuous `f` and `g` on an interval, by
  approximation with finitely supported measures).
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {α : Type*} {s : Set α} {f g : α → ℝ}

/-- **A separating combination from two-point mixtures.** Let `f g : α → ℝ` and `s : Set α`.
If for all `x y ∈ s` and `ρ ∈ [0, 1]`, `ρ f x + (1 - ρ) f y < 0` implies
`0 ≤ ρ g x + (1 - ρ) g y`, then there is `θ ∈ [0, 1]` with `0 ≤ θ f x + (1 - θ) g x` for every
`x ∈ s`.

Source: not stated in the cited source, whose Proposition 3 is proved in its Appendix C by
approximation with finitely supported measures. -/
theorem exists_mixture_nonneg_of_twoPoint
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ ρ ∈ Icc (0 : ℝ) 1,
      ρ * f x + (1 - ρ) * f y < 0 → 0 ≤ ρ * g x + (1 - ρ) * g y) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, 0 ≤ θ * f x + (1 - θ) * g x := by
  -- a single point of `s` never has both values negative
  have hpt : ∀ x ∈ s, f x < 0 → 0 ≤ g x := fun x hx hfx => by
    simpa using h x hx x hx 1 ⟨zero_le_one, le_rfl⟩ (by simpa using hfx)
  have hpt' : ∀ y ∈ s, g y < 0 → 0 ≤ f y := fun y hy hgy => by
    by_contra hc
    exact absurd (hpt y hy (not_le.1 hc)) (not_le.2 hgy)
  -- the bound from a point with `f < 0` lies above the bound from a point with `g < 0`
  have hpair : ∀ x ∈ s, ∀ y ∈ s, f x < 0 → g y < 0 → f x * g y ≤ f y * g x := by
    intro x hx y hy hfx hgy
    by_contra hc
    push Not at hc
    have hfy := hpt' y hy hgy
    have hgx := hpt x hx hfx
    set S := -f x + f y + g x - g y with hS
    have hSpos : 0 < S := by linarith
    set ρ := (f y - g y) / S with hρ
    have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hSpos.le
    have hρ1 : ρ ≤ 1 := (div_le_one hSpos).2 (by linarith)
    have hneg : f y * g x - f x * g y < 0 := by linarith
    have e1 : ρ * f x + (1 - ρ) * f y = (f y * g x - f x * g y) / S := by
      rw [hρ]; field_simp; ring
    have e2 : ρ * g x + (1 - ρ) * g y = (f y * g x - f x * g y) / S := by
      rw [hρ]; field_simp; ring
    have h1 := h x hx y hy ρ ⟨hρ0, hρ1⟩ (by rw [e1]; exact div_neg_of_neg_of_pos hneg hSpos)
    rw [e2] at h1
    exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos hneg hSpos))
  by_cases hne : ∃ y ∈ s, g y < 0
  · -- the slope is the largest lower bound
    set L : Set ℝ := (fun y => -g y / (f y - g y)) '' {y | y ∈ s ∧ g y < 0} with hL
    have hLne : L.Nonempty := by
      obtain ⟨y, hy, hgy⟩ := hne
      exact ⟨_, y, ⟨hy, hgy⟩, rfl⟩
    have hLmem : ∀ y ∈ s, g y < 0 → -g y / (f y - g y) ∈ L := fun y hy hgy => ⟨y, ⟨hy, hgy⟩, rfl⟩
    have hLb : ∀ l ∈ L, 0 < l ∧ l ≤ 1 := by
      rintro l ⟨y, ⟨hy, hgy⟩, rfl⟩
      have hfy := hpt' y hy hgy
      exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have hbdd : BddAbove L := ⟨1, fun l hl => (hLb l hl).2⟩
    set θ := sSup L with hθ
    have hθ1 : θ ≤ 1 := csSup_le hLne fun l hl => (hLb l hl).2
    have hθ0 : 0 ≤ θ := by
      obtain ⟨l, hl⟩ := hLne
      exact (hLb l hl).1.le.trans (le_csSup hbdd hl)
    refine ⟨θ, ⟨hθ0, hθ1⟩, fun x hx => ?_⟩
    by_cases hfx : f x < 0
    · have hgx := hpt x hx hfx
      have hU : θ ≤ g x / (g x - f x) := by
        refine csSup_le hLne ?_
        rintro l ⟨y, ⟨hy, hgy⟩, rfl⟩
        have hfy := hpt' y hy hgy
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [hpair x hx y hy hfx hgy]
      have hden : 0 < g x - f x := by linarith
      have : θ * (g x - f x) ≤ g x := by
        have := mul_le_mul_of_nonneg_right hU hden.le
        rwa [div_mul_cancel₀ _ hden.ne'] at this
      nlinarith
    · push Not at hfx
      by_cases hgx : g x < 0
      · have hlow : -g x / (f x - g x) ≤ θ := le_csSup hbdd (hLmem x hx hgx)
        have hden : 0 < f x - g x := by linarith
        have : -g x ≤ θ * (f x - g x) := by
          have := mul_le_mul_of_nonneg_right hlow hden.le
          rwa [div_mul_cancel₀ _ hden.ne'] at this
        nlinarith
      · push Not at hgx
        have : 0 ≤ 1 - θ := by linarith
        positivity
  · -- no point has `g < 0`: take `θ = 0`
    push Not at hne
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun x hx => by simpa using hne x hx⟩

/-- **Two-point mixtures decide whether a mixture lowers two means.** Let `α` be a measurable space,
`f g : α → ℝ`, and `s : Set α`. Suppose that for all `x y ∈ s` and `ρ ∈ [0, 1]`,
`ρ f x + (1 - ρ) f y < 0` implies `0 ≤ ρ g x + (1 - ρ) g y`. Then for every probability measure
`ν` with `ν`-almost every point in `s` and with `g` integrable, `∫ f dν < 0` implies `0 ≤ ∫ g dν`.
The strictly negative Bochner integral already implies that `f` is integrable with respect to `ν`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Proposition 3 (proof
in Appendix C), for continuous `f` and `g` on a compact interval. The general measurable space,
set, and integrability formulation is local. -/
theorem integral_nonneg_of_twoPoint [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ ρ ∈ Icc (0 : ℝ) 1,
      ρ * f x + (1 - ρ) * f y < 0 → 0 ≤ ρ * g x + (1 - ρ) * g y)
    (hν : ∀ᵐ x ∂ν, x ∈ s) (hg : Integrable g ν)
    (hneg : ∫ x, f x ∂ν < 0) : 0 ≤ ∫ x, g x ∂ν := by
  have hf : Integrable f ν := Integrable.of_integral_ne_zero hneg.ne
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ := exists_mixture_nonneg_of_twoPoint h
  have hint : 0 ≤ ∫ x, (θ * f x + (1 - θ) * g x) ∂ν :=
    integral_nonneg_of_ae (by filter_upwards [hν] with x hx using hθ x hx)
  rw [integral_add (hf.const_mul θ) (hg.const_mul (1 - θ)), integral_const_mul,
    integral_const_mul] at hint
  rcases hθ1.lt_or_eq with hlt | heq
  · have h1 : 0 < 1 - θ := by linarith
    have h2 : θ * ∫ x, f x ∂ν ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 hneg.le
    by_contra hc
    push Not at hc
    nlinarith
  · subst heq
    linarith

end MeasureTheory
