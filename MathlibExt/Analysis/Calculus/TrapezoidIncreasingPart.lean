/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.Convex.HermiteHadamard

/-!
# A trapezoid estimate by the increasing part of the derivative

If `h` is differentiable with `h' = u - v` for continuous nondecreasing `u` and `v`, then the
trapezoid rule with `N` unit steps on `[a, a + N]` exceeds `∫_a^{a+N} h` by at most
`(u(a + N) - u(a))/8`.

## Proof

For a differentiable `g` with continuous nondecreasing derivative, `g` lies above its tangent lines
at the ends of a cell (from the fundamental theorem of calculus and the monotonicity of `g'`).
Integrating the tangent lines over the two halves of the cell gives
`(g(c) + g(c + 1))/2 - ∫_c^{c+1} g ≤ (g'(c + 1) - g'(c))/8`, and the Hermite–Hadamard inequality
(`MetaMathlibExt.hermite_hadamard`) gives that this error is `≥ 0`. Writing `h = U - W + const`
with `U' = u` and `W' = v`, and summing over the cells (Mathlib's
`sum_trapezoidal_error_adjacent_intervals`), gives the estimate.
-/

@[expose] public section

namespace MetaMathlibExt

open Set intervalIntegral MeasureTheory

namespace TrapezoidIncreasingPart

-- The integral of an affine function.
private theorem integral_affine (A B c p q : ℝ) :
    ∫ x in p..q, (A + B * (x - c)) = A * (q - p) + B * ((q - c) ^ 2 - (p - c) ^ 2) / 2 := by
  have h : ∀ x ∈ uIcc p q,
      HasDerivAt (fun x => A * x + B * (x - c) ^ 2 / 2) (A + B * (x - c)) x := by
    intro x _
    have h1 := (hasDerivAt_id' x).const_mul A
    have h2 : HasDerivAt (fun y => (y - c) ^ 2) (2 * (x - c)) x := by
      have := (hasDerivAt_pow 2 (x - c)).comp x ((hasDerivAt_id' x).sub_const c)
      simpa [Function.comp_def] using this
    have := h1.add ((h2.const_mul B).div_const 2)
    convert this using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun x => A + B * (x - c)).intervalIntegrable _ _)]
  ring

variable {g g' : ℝ → ℝ}

-- `g(t) - g(s) = ∫_s^t g'`.
private theorem sub_eq_integral (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') (s t : ℝ) :
    g t - g s = ∫ x in s..t, g' x :=
  (integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hc.intervalIntegrable _ _)).symm

-- The tangent line at the left end lies below `g`.
private theorem tangent_left_le (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    (hm : Monotone g') {c t : ℝ} (ht : c ≤ t) : g c + g' c * (t - c) ≤ g t := by
  have h := sub_eq_integral hg hc c t
  have : ∫ _ in c..t, g' c ≤ ∫ x in c..t, g' x :=
    integral_mono_on ht (intervalIntegrable_const (μ := volume)) (hc.intervalIntegrable _ _)
      fun x hx => hm hx.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

-- The tangent line at the right end lies below `g`.
private theorem tangent_right_le (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    (hm : Monotone g') {d t : ℝ} (ht : t ≤ d) : g d - g' d * (d - t) ≤ g t := by
  have h := sub_eq_integral hg hc t d
  have : ∫ x in t..d, g' x ≤ ∫ _ in t..d, g' d :=
    integral_mono_on ht (hc.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume))
      fun x hx => hm hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

-- The trapezoid error of `g` on `[c, c + 1]` is at most `(g'(c + 1) - g'(c))/8`.
private theorem trapezoid_error_le (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    (hm : Monotone g') (c : ℝ) :
    (g c + g (c + 1)) / 2 - ∫ x in c..c + 1, g x ≤ (g' (c + 1) - g' c) / 8 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have h1 : ∫ x in c..c + 1 / 2, (g c + g' c * (x - c)) ≤ ∫ x in c..c + 1 / 2, g x :=
    integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun x => g c + g' c * (x - c)).intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _) fun x hx => tangent_left_le hg hc hm hx.1
  have h2 : ∫ x in c + 1 / 2..c + 1, (g (c + 1) + g' (c + 1) * (x - (c + 1))) ≤
      ∫ x in c + 1 / 2..c + 1, g x :=
    integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun x => g (c + 1) + g' (c + 1) * (x - (c + 1))).intervalIntegrable
        _ _)
      (hgc.intervalIntegrable _ _) fun x hx => by
        have := tangent_right_le hg hc hm hx.2
        have e : g' (c + 1) * (x - (c + 1)) = -(g' (c + 1) * (c + 1 - x)) := by ring
        linarith
  rw [integral_affine] at h1 h2
  have h1' : g c / 2 + g' c / 8 ≤ ∫ x in c..c + 1 / 2, g x := by
    convert h1 using 1; ring
  have h2' : g (c + 1) / 2 - g' (c + 1) / 8 ≤ ∫ x in c + 1 / 2..c + 1, g x := by
    convert h2 using 1; ring
  rw [← integral_add_adjacent_intervals (hgc.intervalIntegrable c (c + 1 / 2))
    (hgc.intervalIntegrable (c + 1 / 2) (c + 1))]
  linarith

-- The trapezoid error of `g` on `[c, c + 1]` is nonnegative (Hermite–Hadamard).
private theorem trapezoid_error_nonneg (hg : ∀ x, HasDerivAt g (g' x) x) (hm : Monotone g')
    (c : ℝ) : 0 ≤ (g c + g (c + 1)) / 2 - ∫ x in c..c + 1, g x := by
  have hconv : ConvexOn ℝ univ g :=
    Monotone.convexOn_univ_of_deriv (fun x => (hg x).differentiableAt)
      (by simpa only [funext fun x => (hg x).deriv] using hm)
  have := (hermite_hadamard (by linarith : c < c + 1) (hconv.subset (subset_univ _)
    (convex_Icc _ _))).2
  rw [show c + 1 - c = 1 by ring, div_one, one_mul] at this
  linarith

end TrapezoidIncreasingPart

open TrapezoidIncreasingPart

/-- **A trapezoid estimate by the increasing part of the derivative.** Let `h : ℝ → ℝ` be
differentiable, and suppose that `h' = u - v` with `u, v : ℝ → ℝ` continuous and nondecreasing.
Then for every real `a` and every `N ∈ ℕ`, the trapezoid rule with `N` unit steps on `[a, a + N]`
exceeds the integral by at most `(u(a + N) - u(a))/8`:
$$\frac{h(a) + h(a + N)}{2} + \sum_{k = 1}^{N - 1} h(a + k) - \int_a^{a + N} h
  \le \frac{u(a + N) - u(a)}{8}.$$

The left side is Mathlib's `trapezoidal_error h N a (a + N)`.

Source: recomputed (the tangent-line inequality and the Hermite–Hadamard inequality for convex
functions); it is the sum estimate in the proof of Oesterlé's first example, *Nombres de classes des
corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323,
§3.3, Exemples 1) (p. 316), whose proof the exposé defers to the announced article [Oe]. -/
theorem trapezoidal_error_le_sub_div_eight {h u v : ℝ → ℝ} (hh : ∀ x, HasDerivAt h (u x - v x) x)
    (hu : Continuous u) (hv : Continuous v) (hum : Monotone u) (hvm : Monotone v) (a : ℝ)
    (N : ℕ) : trapezoidal_error h N a (a + N) ≤ (u (a + N) - u a) / 8 := by
  set U : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, u t with hU
  set W : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, v t with hW
  have hUd : ∀ x, HasDerivAt U (u x) x := fun x => (hu.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hWd : ∀ x, HasDerivAt W (v x) x := fun x => (hv.integral_hasStrictDerivAt 0 x).hasDerivAt
  -- `h = U - W + C`.
  have hconst : ∀ x, h x - U x + W x = h 0 - U 0 + W 0 := by
    have hd : ∀ x, HasDerivAt (fun x => h x - U x + W x) 0 x := fun x => by
      have := ((hh x).sub (hUd x)).add (hWd x)
      simp only [sub_sub_cancel_left, neg_add_cancel] at this
      convert this using 1
    intro x
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun x => (hUd x).continuousAt
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun x => (hWd x).continuousAt
  have hcell : ∀ c : ℝ, (h c + h (c + 1)) / 2 - ∫ x in c..c + 1, h x ≤ (u (c + 1) - u c) / 8 := by
    intro c
    set C := h 0 - U 0 + W 0
    have hhx : ∀ x, h x = U x - W x + C := fun x => by linarith [hconst x]
    have hint : ∫ x in c..c + 1, h x = (∫ x in c..c + 1, U x) - (∫ x in c..c + 1, W x) + C := by
      simp_rw [hhx]
      have hUW : Continuous fun x => U x - W x := hUc.sub hWc
      rw [intervalIntegral.integral_add (hUW.intervalIntegrable _ _)
          (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_sub (hUc.intervalIntegrable _ _)
          (hWc.intervalIntegrable _ _), intervalIntegral.integral_const]
      simp
    have e1 := trapezoid_error_le hUd hu hum c
    have e2 := trapezoid_error_nonneg hWd hvm c
    rw [hint, hhx c, hhx (c + 1)]
    linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [trapezoidal_error_eq]
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun x => (hh x).continuousAt
  have hsum := sum_trapezoidal_error_adjacent_intervals (f := h) (a := a) (h := 1) hN
    (hhc.intervalIntegrable _ _)
  simp only [mul_one] at hsum
  rw [← hsum]
  calc ∑ k ∈ Finset.range N, trapezoidal_error h 1 (a + k) (a + (k + 1))
      ≤ ∑ k ∈ Finset.range N, (u (a + (k + 1 : ℕ)) - u (a + k)) / 8 :=
        Finset.sum_le_sum fun k _ => by
          have := hcell (a + k)
          rw [trapezoidal_error, trapezoidal_integral_one]
          push_cast
          rw [← add_assoc] at *
          simp only [add_sub_cancel_left] at *
          linarith
    _ = (u (a + N) - u a) / 8 := by
        rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ => u (a + k))]
        simp

end MetaMathlibExt
