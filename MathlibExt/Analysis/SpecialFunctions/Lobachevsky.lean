/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.Ramanujan.Part1Ch9Entry13Bernoulligen

import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension

/-!
# The Lobachevsky function

The Lobachevsky function is `Л(θ) = -∫₀^θ log |2 sin t| dt` (`Real.lobachevsky`). It computes
volumes of hyperbolic polyhedra: an ideal tetrahedron in hyperbolic `3`-space with dihedral angles
`α, β, γ` has volume `Л(α) + Л(β) + Л(γ)`. The integrand has logarithmic singularities at the
multiples of `π`, but it is integrable on every bounded interval, so the Lebesgue interval integral
used here is the improper integral of the classical definition.

## Main results

* `Real.continuous_lobachevsky`, `Real.lobachevsky_periodic`, `Real.lobachevsky_neg`: `Л` is
  continuous, `π`-periodic and odd; in particular `Л(kπ) = 0` and `Л(π/2) = 0`.
* `Real.hasDerivAt_lobachevsky`: `Л'(θ) = -log |2 sin θ|` where `sin θ ≠ 0`.
* `Real.lobachevsky_nat_mul`: the multiplication formula
  `Л(nθ) = n ∑_{j<n} Л(θ + jπ/n)` for `n ≥ 1`, and its case `n = 2`, `Real.lobachevsky_two_mul`:
  `Л(2θ) = 2 Л(θ) - 2 Л(π/2 - θ)`.
* `Real.lobachevsky_nonneg`: `Л ≥ 0` on `[0, π/2]`; `Л` is strictly increasing on `[0, π/6]` and
  strictly decreasing on `[π/6, 5π/6]` (`Real.strictMonoOn_lobachevsky`,
  `Real.strictAntiOn_lobachevsky`).
* `Real.hasSum_lobachevsky`: the Fourier series `Л(θ) = ½ ∑_{n ≥ 1} sin(2nθ) / n²`, and
  `Real.lobachevsky_eq_chapter9Clausen`: `Л(θ)` is half the Clausen function `∑ sin (2nθ) / n²`
  of `MathlibExt.Analysis.Ramanujan.Part1Ch9.Entry13Bernoulligen`.
* `Real.lobachevsky_add_lobachevsky_add_lobachevsky_le` and
  `Real.lobachevsky_add_lobachevsky_add_lobachevsky_eq_iff`: for `α, β, γ ≥ 0` with
  `α + β + γ = π`, `Л(α) + Л(β) + Л(γ) ≤ 3 Л(π/3)`, with equality exactly at `α = β = γ = π/3`; and
  `Real.setOf_lobachevsky_add_lobachevsky_add_lobachevsky_eq_Ioc`: for positive such angles these
  sums fill `(0, 3 Л(π/3)]`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics
  149, Springer, 2019, §10.4 (the Lobachevsky function: continuity, periodicity and oddness, the
  derivative, the multiplication formula, the Fourier series, and the Lobachevsky-function part of
  the maximization of `Л(α) + Л(β) + Л(γ)` over the angles of a triangle).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace Real

/-- The Lobachevsky function `Л(θ) = -∫₀^θ log |2 sin t| dt`. The integrand is integrable on every
bounded interval (`Real.intervalIntegrable_log_abs_two_mul_sin`). -/
noncomputable def lobachevsky (θ : ℝ) : ℝ := -∫ t in (0 : ℝ)..θ, log |2 * sin t|

/-- The function `t ↦ log |2 sin t|` is integrable on every bounded interval. -/
theorem intervalIntegrable_log_abs_two_mul_sin (a b : ℝ) :
    IntervalIntegrable (fun t ↦ log |2 * sin t|) volume a b := by
  have h : MeromorphicOn (fun t : ℝ ↦ 2 * sin t) (uIcc a b) :=
    (analyticOnNhd_const.mul analyticOnNhd_sin).meromorphicOn
  have e : (fun t ↦ log |2 * sin t|) = log ∘ fun t ↦ 2 * sin t := funext fun t ↦ log_abs _
  rw [e]
  exact h.intervalIntegrable_log

/-- `∫₀^π log |2 sin t| dt = 0`, that is, the Lobachevsky function vanishes at `π`. -/
theorem integral_log_abs_two_mul_sin_zero_pi : ∫ t in (0 : ℝ)..π, log |2 * sin t| = 0 := by
  have h1 : ∫ t in (0 : ℝ)..π, log |2 * sin t| = ∫ t in (0 : ℝ)..π, (log 2 + log (sin t)) := by
    rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rw [log_abs, log_mul (by norm_num) hs.ne']
  rw [h1, intervalIntegral.integral_add (g := fun t ↦ log (sin t)) intervalIntegrable_const
    intervalIntegrable_log_sin, integral_log_sin_zero_pi]
  simp
  ring

/-- `∫_a^b log |2 sin t| dt = Л(a) - Л(b)`, where `Л` is the Lobachevsky function. -/
theorem integral_log_abs_two_mul_sin (a b : ℝ) :
    ∫ t in a..b, log |2 * sin t| = lobachevsky a - lobachevsky b := by
  rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_log_abs_two_mul_sin 0 b)
    (intervalIntegrable_log_abs_two_mul_sin 0 a)]
  simp only [lobachevsky]
  ring

/-- The Lobachevsky function vanishes at `0`. -/
@[simp]
theorem lobachevsky_zero : lobachevsky 0 = 0 := by simp [lobachevsky]

/-- The Lobachevsky function vanishes at `π`. -/
@[simp]
theorem lobachevsky_pi : lobachevsky π = 0 := by
  simp only [lobachevsky, integral_log_abs_two_mul_sin_zero_pi, neg_zero]

/-- The Lobachevsky function satisfies `Л(θ + π) = Л(θ)`. -/
theorem lobachevsky_add_pi (θ : ℝ) : lobachevsky (θ + π) = lobachevsky θ := by
  have hper : Function.Periodic (fun t ↦ log |2 * sin t|) π := fun t ↦ by
    simp [sin_add_pi]
  unfold lobachevsky
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ)
    (intervalIntegrable_log_abs_two_mul_sin _ _) (intervalIntegrable_log_abs_two_mul_sin _ _),
    hper.intervalIntegral_add_eq θ 0, zero_add, integral_log_abs_two_mul_sin_zero_pi, add_zero]

/-- The Lobachevsky function is `π`-periodic. -/
theorem lobachevsky_periodic : Function.Periodic lobachevsky π := lobachevsky_add_pi

/-- The Lobachevsky function is odd: `Л(-θ) = -Л(θ)`. -/
theorem lobachevsky_neg (θ : ℝ) : lobachevsky (-θ) = -lobachevsky θ := by
  unfold lobachevsky
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := θ) fun t ↦ log |2 * sin t|
  simp only [sin_neg, mul_neg, abs_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm (-θ) 0, ← h]

/-- The Lobachevsky function satisfies `Л(π - θ) = -Л(θ)`. -/
theorem lobachevsky_pi_sub (θ : ℝ) : lobachevsky (π - θ) = -lobachevsky θ := by
  rw [sub_eq_neg_add, lobachevsky_add_pi, lobachevsky_neg]

/-- The Lobachevsky function vanishes at `π/2`. -/
@[simp]
theorem lobachevsky_pi_div_two : lobachevsky (π / 2) = 0 := by
  have h := lobachevsky_pi_sub (π / 2)
  rw [show π - π / 2 = π / 2 by ring] at h
  linarith

/-- The Lobachevsky function vanishes at every integer multiple `kπ` of `π`. -/
@[simp]
theorem lobachevsky_int_mul_pi (k : ℤ) : lobachevsky (k * π) = 0 := by
  simpa using lobachevsky_periodic.int_mul k 0

/-- The Lobachevsky function is continuous. -/
@[continuity, fun_prop]
theorem continuous_lobachevsky : Continuous lobachevsky :=
  (intervalIntegral.continuous_primitive intervalIntegrable_log_abs_two_mul_sin 0).neg

/-- The derivative of the Lobachevsky function: `Л'(θ) = -log |2 sin θ|` wherever `sin θ ≠ 0`. -/
theorem hasDerivAt_lobachevsky {θ : ℝ} (hθ : sin θ ≠ 0) :
    HasDerivAt lobachevsky (-log |2 * sin θ|) θ := by
  have hmeas : Measurable fun t ↦ log |2 * sin t| := by fun_prop
  have hc : ContinuousAt (fun t ↦ log |2 * sin t|) θ :=
    ContinuousAt.log (by fun_prop) (by simpa using hθ)
  exact (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_log_abs_two_mul_sin 0 θ)
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hc).neg

/-- A characterization of the Lobachevsky function `Л` on `[0, π]` by its derivative: if `G` is
continuous on `[0, π]`, `G 0 = 0` and `G' t = -log |2 sin t|` for `0 < t < π`, then `G θ = Л(θ)`
for `0 ≤ θ ≤ π`. -/
theorem eq_lobachevsky_of_hasDerivAt {G : ℝ → ℝ} (hG0 : G 0 = 0)
    (hGc : ContinuousOn G (Icc 0 π))
    (hGd : ∀ t ∈ Ioo (0 : ℝ) π, HasDerivAt G (-log |2 * sin t|) t) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθπ : θ ≤ π) : G θ = lobachevsky θ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ0
    (hGc.mono (Icc_subset_Icc_right hθπ))
    (f' := fun t ↦ -log |2 * sin t|) (fun t ht ↦ hGd t ⟨ht.1, ht.2.trans_le hθπ⟩)
    (intervalIntegrable_log_abs_two_mul_sin 0 θ).neg
  rw [intervalIntegral.integral_neg] at hftc
  unfold lobachevsky
  linarith

/-! ### The multiplication formula -/

private theorem norm_exp_two_mul_I_sub_one (s : ℝ) :
    ‖Complex.exp (↑(2 * s) * Complex.I) - 1‖ = |2 * sin s| := by
  have hre : (Complex.exp (↑(2 * s) * Complex.I) - 1).re = cos (2 * s) - 1 := by
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (↑(2 * s) * Complex.I) - 1).im = sin (2 * s) := by
    rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, sub_zero]
  have hsq : ‖Complex.exp (↑(2 * s) * Complex.I) - 1‖ ^ 2 = |2 * sin s| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq_abs, cos_two_mul, sin_two_mul]
    nlinarith [sin_sq_add_cos_sq s]
  exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 hsq

/-- A product formula for the sine: for `n ≠ 0`, `|2 sin (n t)| = ∏_{j<n} |2 sin (t + jπ/n)|`. -/
theorem abs_two_mul_sin_nat_mul {n : ℕ} (hn₀ : n ≠ 0) (t : ℝ) :
    |2 * sin (n * t)| = ∏ j ∈ Finset.range n, |2 * sin (t + j * π / n)| := by
  have hn : 0 < n := Nat.pos_of_ne_zero hn₀
  set μ : ℂ := (Complex.exp (2 * π * Complex.I / n))⁻¹ with hμdef
  have hμ : IsPrimitiveRoot μ n := (Complex.isPrimitiveRoot_exp n hn.ne').inv
  have hpoly := X_pow_sub_C_eq_prod hμ hn (one_pow (M := ℂ) n)
  set z : ℂ := Complex.exp (↑(2 * t) * Complex.I) with hz
  have hev := congrArg (Polynomial.eval z) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, mul_one] at hev
  have hzn : z ^ n = Complex.exp (↑(2 * (n * t)) * Complex.I) := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hμpow : ∀ j : ℕ, μ ^ j = Complex.exp (↑(-(2 * (j * π / n))) * Complex.I) := by
    intro j
    rw [hμdef, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    push_cast
    field_simp
  have key : ∀ j : ℕ, ‖z - μ ^ j‖ = |2 * sin (t + j * π / n)| := by
    intro j
    have : z - μ ^ j = Complex.exp (↑(-(2 * (j * π / n))) * Complex.I) *
        (Complex.exp (↑(2 * (t + j * π / n)) * Complex.I) - 1) := by
      rw [hμpow, hz, mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_two_mul_I_sub_one]
  rw [← norm_exp_two_mul_I_sub_one, ← hzn, hev, norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ key j

private theorem sum_lobachevsky_nat_mul_pi_div (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ Finset.range n, lobachevsky (j * π / n) = 0 := by
  set a : ℕ → ℝ := fun j ↦ lobachevsky (j * π / n) with ha
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hshift : ∑ j ∈ Finset.range n, a (j + 1) = ∑ j ∈ Finset.range n, a j := by
    have h1 := Finset.sum_range_succ' a n
    have h2 := Finset.sum_range_succ a n
    have ha0 : a 0 = 0 := by simp [ha]
    have han : a n = 0 := by
      simp only [ha]
      rw [show (n : ℝ) * π / n = π by field_simp]
      exact lobachevsky_pi
    linarith
  have hrefl := Finset.sum_range_reflect (fun j ↦ a (j + 1)) n
  have hneg : ∀ j ∈ Finset.range n, a (n - 1 - j + 1) = -a j := by
    intro j hj
    have hj' : j < n := Finset.mem_range.1 hj
    have : n - 1 - j + 1 = n - j := by omega
    simp only [ha, this]
    rw [Nat.cast_sub hj'.le, show ((n : ℝ) - j) * π / n = π - j * π / n by field_simp]
    exact lobachevsky_pi_sub _
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, hshift] at hrefl
  linarith

/-- **Multiplication formula for the Lobachevsky function.** For every natural number `n ≠ 0`
and every real `θ`, `Л(nθ) = n ∑_{j=0}^{n-1} Л(θ + jπ/n)`. -/
theorem lobachevsky_nat_mul {n : ℕ} (hn₀ : n ≠ 0) (θ : ℝ) :
    lobachevsky (n * θ) = n * ∑ j ∈ Finset.range n, lobachevsky (θ + j * π / n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero hn₀
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- the pointwise identity holds off the countable zero set of `sin (n t)`
  have hcount : ({t : ℝ | sin (n * t) = 0} : Set ℝ).Countable := by
    refine (countable_range fun k : ℤ ↦ (k : ℝ) * π / n).mono fun t ht ↦ ?_
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 ht
    exact ⟨k, by simp only; rw [hk]; field_simp⟩
  have hae : ∀ᵐ t ∂volume, log |2 * sin (n * t)| =
      ∑ j ∈ Finset.range n, log |2 * sin (t + j * π / n)| := by
    have := hcount.measure_zero volume
    rw [measure_eq_zero_iff_ae_notMem] at this
    filter_upwards [this] with t ht
    have hs : sin (n * t) ≠ 0 := ht
    have hprod := abs_two_mul_sin_nat_mul hn₀ t
    have hne : ∀ j ∈ Finset.range n, |2 * sin (t + j * π / n)| ≠ 0 := by
      have : ∏ j ∈ Finset.range n, |2 * sin (t + j * π / n)| ≠ 0 := by
        rw [← hprod]
        simpa using hs
      exact Finset.prod_ne_zero_iff.1 this
    rw [hprod, log_prod hne]
  have hint : ∫ t in (0 : ℝ)..θ, log |2 * sin (n * t)| =
      ∑ j ∈ Finset.range n, ∫ t in (0 : ℝ)..θ, log |2 * sin (t + j * π / n)| := by
    rw [← intervalIntegral.integral_finsetSum]
    · exact intervalIntegral.integral_congr_ae (hae.mono fun t ht _ ↦ ht)
    · intro j _
      simpa using (intervalIntegrable_log_abs_two_mul_sin (j * π / n)
        (θ + j * π / n)).comp_add_right (j * π / n)
  rw [intervalIntegral.integral_comp_mul_left (fun t ↦ log |2 * sin t|) hnR, mul_zero,
    smul_eq_mul] at hint
  have hterm : ∀ j ∈ Finset.range n, ∫ t in (0 : ℝ)..θ, log |2 * sin (t + j * π / n)| =
      -lobachevsky (θ + j * π / n) + lobachevsky (j * π / n) := by
    intro j _
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ log |2 * sin t|), zero_add,
      integral_log_abs_two_mul_sin]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum_lobachevsky_nat_mul_pi_div n hn,
    add_zero, Finset.sum_neg_distrib] at hint
  have : lobachevsky (n * θ) = -∫ t in (0 : ℝ)..n * θ, log |2 * sin t| := rfl
  rw [inv_mul_eq_iff_eq_mul₀ hnR] at hint
  rw [this, hint]
  ring

/-- The duplication formula `Л(2θ) = 2 Л(θ) - 2 Л(π/2 - θ)` for the Lobachevsky function, the
case `n = 2` of the multiplication formula. -/
theorem lobachevsky_two_mul (θ : ℝ) :
    lobachevsky (2 * θ) = 2 * lobachevsky θ - 2 * lobachevsky (π / 2 - θ) := by
  have h := lobachevsky_nat_mul (n := 2) two_ne_zero θ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, zero_mul, zero_div, add_zero, zero_add, one_mul] at h
  have h2 : lobachevsky (θ + π / 2) = -lobachevsky (π / 2 - θ) := by
    rw [← lobachevsky_neg, show -(π / 2 - θ) = θ + π / 2 - π by ring]
    have := lobachevsky_add_pi (θ + π / 2 - π)
    rwa [sub_add_cancel] at this
  rw [h, h2]
  ring

/-- The Lobachevsky function satisfies `Л(π/3) = (2/3) Л(π/6)`. -/
theorem lobachevsky_pi_div_three : lobachevsky (π / 3) = 2 / 3 * lobachevsky (π / 6) := by
  have h := lobachevsky_two_mul (π / 6)
  rw [show 2 * (π / 6) = π / 3 by ring, show π / 2 - π / 6 = π / 3 by ring] at h
  linarith

/-! ### Monotonicity and sign -/

private theorem sin_lt_half {t : ℝ} (h0 : 0 < t) (h1 : t < π / 6) : sin t < 1 / 2 := by
  rw [← sin_pi_div_six]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) h1

/-- The Lobachevsky function is strictly increasing on `[0, π/6]`. -/
theorem strictMonoOn_lobachevsky : StrictMonoOn lobachevsky (Icc 0 (π / 6)) := by
  have hpi := pi_pos
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_lobachevsky.continuousOn
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  rw [(hasDerivAt_lobachevsky hs.ne').deriv, abs_of_pos (by linarith), neg_pos]
  exact log_neg (by linarith) (by linarith [sin_lt_half ht.1 ht.2])

/-- The Lobachevsky function is increasing on `[0, π/6]`. -/
theorem monotoneOn_lobachevsky : MonotoneOn lobachevsky (Icc 0 (π / 6)) :=
  strictMonoOn_lobachevsky.monotoneOn

/-- The Lobachevsky function is strictly decreasing on `[π/6, 5π/6]`. -/
theorem strictAntiOn_lobachevsky : StrictAntiOn lobachevsky (Icc (π / 6) (5 * π / 6)) := by
  have hpi := pi_pos
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_lobachevsky.continuousOn
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  rw [(hasDerivAt_lobachevsky hs.ne').deriv, abs_of_pos (by linarith), neg_lt_zero]
  refine log_pos ?_
  have : 1 / 2 < sin t := by
    rcases le_total t (π / 2) with h | h
    · rw [← sin_pi_div_six]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h ht.1
    · rw [← sin_pi_sub, ← sin_pi_div_six]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.2])
  linarith

/-- The Lobachevsky function is decreasing on `[π/6, 5π/6]`. -/
theorem antitoneOn_lobachevsky : AntitoneOn lobachevsky (Icc (π / 6) (5 * π / 6)) :=
  strictAntiOn_lobachevsky.antitoneOn

/-- The Lobachevsky function is positive at `π/6`. -/
theorem lobachevsky_pi_div_six_pos : 0 < lobachevsky (π / 6) := by
  have hpi := pi_pos
  unfold lobachevsky
  rw [neg_pos, ← neg_pos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_log_abs_two_mul_sin _ _).neg (fun t ht ↦ ?_) (by linarith)
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  rw [abs_of_pos (by linarith), neg_pos]
  exact log_neg (by linarith) (by linarith [sin_lt_half ht.1 ht.2])

/-- The Lobachevsky function is positive at `π/3`. -/
theorem lobachevsky_pi_div_three_pos : 0 < lobachevsky (π / 3) := by
  rw [lobachevsky_pi_div_three]
  have := lobachevsky_pi_div_six_pos
  positivity

/-- The Lobachevsky function is nonnegative on `[0, π/2]`. -/
theorem lobachevsky_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : 0 ≤ lobachevsky θ := by
  have hpi := pi_pos
  rcases le_total θ (π / 6) with hθ | hθ
  · simpa using monotoneOn_lobachevsky ⟨le_rfl, by linarith⟩ ⟨h0, hθ⟩ h0
  · simpa using antitoneOn_lobachevsky ⟨hθ, by linarith⟩ ⟨by linarith, by linarith⟩ h1

/-! ### The maximum of `Л(α) + Л(β) + Л(γ)` for `α + β + γ = π` -/

section AngleSum

/-- `Л(α) + Л(β) + Л(π - α - β)`, as a function of `(α, β)`. -/
private noncomputable def angleSum (p : ℝ × ℝ) : ℝ :=
  lobachevsky p.1 + lobachevsky p.2 + lobachevsky (π - p.1 - p.2)

/-- The triangle `α, β ≥ 0`, `α + β ≤ π`. -/
private def angleSimplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ π}

private theorem isCompact_angleSimplex : IsCompact angleSimplex := by
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π))
    |>.of_isClosed_subset ?_ ?_
  · have : angleSimplex = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | 0 ≤ p.2} ∩ {p | p.1 + p.2 ≤ π} := by
      ext p
      simp [angleSimplex, and_assoc]
    rw [this]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  · rintro p ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

private theorem continuous_angleSum : Continuous angleSum := by
  unfold angleSum
  fun_prop

private theorem angleSum_boundary {p : ℝ × ℝ} (hb : p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = π) :
    angleSum p = 0 := by
  unfold angleSum
  rcases hb with h | h | h
  · rw [h, lobachevsky_zero, sub_zero, lobachevsky_pi_sub]
    ring
  · rw [h, lobachevsky_zero, sub_zero, lobachevsky_pi_sub]
    ring
  · rw [show π - p.1 - p.2 = 0 by linarith, lobachevsky_zero,
      show p.2 = π - p.1 by linarith, lobachevsky_pi_sub]
    ring

private theorem angleSum_regular : angleSum (π / 3, π / 3) = 3 * lobachevsky (π / 3) := by
  simp only [angleSum]
  rw [show π - π / 3 - π / 3 = π / 3 by ring]
  ring

private theorem eq_of_sin_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < π)
    (h : sin a = sin b) : a = b := by
  have h1 := sin_sub_sin a b
  have hc : 0 < cos ((a + b) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : sin ((a - b) / 2) = 0 := by
    rw [h, sub_self] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hc.ne'
  have : (a - b) / 2 = 0 := by
    apply injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [hs, sin_zero]
  linarith

private theorem sin_eq_of_log_eq {a b : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hb' : b < π)
    (h : -log |2 * sin a| = -log |2 * sin b|) : sin a = sin b := by
  have hsa := sin_pos_of_pos_of_lt_pi ha ha'
  have hsb := sin_pos_of_pos_of_lt_pi hb hb'
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith), neg_inj] at h
  have := log_injOn_pos (mem_Ioi.2 (by linarith : (0 : ℝ) < 2 * sin a))
    (mem_Ioi.2 (by linarith : (0 : ℝ) < 2 * sin b)) h
  linarith

/-- At an interior global minimum or maximum of `angleSum` on the simplex (all three angles
positive), the three angles have equal sines. -/
private theorem critical_sin_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = π)
    (hext : (∀ q ∈ angleSimplex, angleSum q ≤ angleSum (a, b)) ∨
      (∀ q ∈ angleSimplex, angleSum (a, b) ≤ angleSum q)) :
    sin a = sin b ∧ sin b = sin c := by
  have hpi := pi_pos
  have hsa : sin a ≠ 0 := (sin_pos_of_pos_of_lt_pi ha (by linarith)).ne'
  have hsb : sin b ≠ 0 := (sin_pos_of_pos_of_lt_pi hb (by linarith)).ne'
  have hsc : sin c ≠ 0 := (sin_pos_of_pos_of_lt_pi hc (by linarith)).ne'
  -- along `(a + t, b - t)`, with `c` fixed
  have g1ext : IsLocalExtr (fun t ↦ angleSum (a + t, b - t)) 0 := by
    have hnb : ∀ᶠ t in 𝓝 (0 : ℝ), (a + t, b - t) ∈ angleSimplex := by
      filter_upwards [lt_mem_nhds (by linarith : -a < 0), gt_mem_nhds hb] with t ht1 ht2
      exact ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
    rcases hext with hmax | hmin
    · right
      filter_upwards [hnb] with t ht
      simpa using hmax _ ht
    · left
      filter_upwards [hnb] with t ht
      simpa using hmin _ ht
  have g1d : HasDerivAt (fun t ↦ angleSum (a + t, b - t))
      (-log |2 * sin a| - -log |2 * sin b|) 0 := by
    have d1 : HasDerivAt (fun t ↦ lobachevsky (a + t)) (-log |2 * sin a|) 0 :=
      HasDerivAt.comp_const_add a 0 (by simpa using hasDerivAt_lobachevsky hsa)
    have d2 : HasDerivAt (fun t ↦ lobachevsky (b - t)) (-(-log |2 * sin b|)) 0 :=
      HasDerivAt.comp_const_sub b 0 (by simpa using hasDerivAt_lobachevsky hsb)
    have key : (fun t ↦ angleSum (a + t, b - t)) =
        fun t ↦ lobachevsky (a + t) + lobachevsky (b - t) + lobachevsky c := by
      funext t
      simp only [angleSum]
      rw [show π - (a + t) - (b - t) = c by linarith]
    rw [key]
    convert (d1.add d2).add_const (lobachevsky c) using 1
  -- along `(a, b + t)`, with `a` fixed
  have g2ext : IsLocalExtr (fun t ↦ angleSum (a, b + t)) 0 := by
    have hnb : ∀ᶠ t in 𝓝 (0 : ℝ), (a, b + t) ∈ angleSimplex := by
      filter_upwards [lt_mem_nhds (by linarith : -b < 0), gt_mem_nhds hc] with t ht1 ht2
      exact ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
    rcases hext with hmax | hmin
    · right
      filter_upwards [hnb] with t ht
      simpa using hmax _ ht
    · left
      filter_upwards [hnb] with t ht
      simpa using hmin _ ht
  have g2d : HasDerivAt (fun t ↦ angleSum (a, b + t))
      (-log |2 * sin b| - -log |2 * sin c|) 0 := by
    have d1 : HasDerivAt (fun t ↦ lobachevsky (b + t)) (-log |2 * sin b|) 0 :=
      HasDerivAt.comp_const_add b 0 (by simpa using hasDerivAt_lobachevsky hsb)
    have d2 : HasDerivAt (fun t ↦ lobachevsky (c - t)) (-(-log |2 * sin c|)) 0 :=
      HasDerivAt.comp_const_sub c 0 (by simpa using hasDerivAt_lobachevsky hsc)
    have key : (fun t ↦ angleSum (a, b + t)) =
        fun t ↦ lobachevsky a + (lobachevsky (b + t) + lobachevsky (c - t)) := by
      funext t
      simp only [angleSum]
      rw [show π - a - (b + t) = c - t by linarith]
      ring
    rw [key]
    convert (d1.add d2).const_add (lobachevsky a) using 1
  have e1 := g1ext.hasDerivAt_eq_zero g1d
  have e2 := g2ext.hasDerivAt_eq_zero g2d
  exact ⟨sin_eq_of_log_eq ha (by linarith) hb (by linarith) (by linarith),
    sin_eq_of_log_eq hb (by linarith) hc (by linarith) (by linarith)⟩

/-- An interior global minimum or maximum of `angleSum` on the simplex (all three angles positive)
is the equilateral point. -/
private theorem eq_regular_of_critical {r : ℝ × ℝ} (h1 : 0 < r.1) (h2 : 0 < r.2)
    (h3 : 0 < π - r.1 - r.2)
    (hext : (∀ q ∈ angleSimplex, angleSum q ≤ angleSum r) ∨
      (∀ q ∈ angleSimplex, angleSum r ≤ angleSum q)) :
    r = (π / 3, π / 3) := by
  obtain ⟨s1, s2⟩ := critical_sin_eq h1 h2 h3 (by ring) hext
  have e1 := eq_of_sin_eq h1 h2 (by linarith) s1
  have e2 := eq_of_sin_eq h2 h3 (by linarith) s2
  exact Prod.ext (by simp; linarith) (by simp; linarith)

private theorem maximizer_eq {p : ℝ × ℝ} (hp : p ∈ angleSimplex)
    (hmax : ∀ q ∈ angleSimplex, angleSum q ≤ angleSum p) : p = (π / 3, π / 3) := by
  have hpi := pi_pos
  have hreg : (π / 3, π / 3) ∈ angleSimplex :=
    ⟨show (0 : ℝ) ≤ π / 3 by positivity, show (0 : ℝ) ≤ π / 3 by positivity,
      show π / 3 + π / 3 ≤ π by linarith⟩
  have hpos : 0 < angleSum p := by
    have := hmax _ hreg
    rw [angleSum_regular] at this
    linarith [lobachevsky_pi_div_three_pos]
  obtain ⟨h1, h2, h3⟩ := hp
  have ha : 0 < p.1 := lt_of_le_of_ne h1 fun h ↦ by
    rw [angleSum_boundary (Or.inl h.symm)] at hpos
    exact lt_irrefl _ hpos
  have hb : 0 < p.2 := lt_of_le_of_ne h2 fun h ↦ by
    rw [angleSum_boundary (Or.inr (Or.inl h.symm))] at hpos
    exact lt_irrefl _ hpos
  have hc : 0 < π - p.1 - p.2 := by
    rcases lt_or_eq_of_le h3 with h | h
    · linarith
    · rw [angleSum_boundary (Or.inr (Or.inr h))] at hpos
      exact absurd hpos (lt_irrefl _)
  exact eq_regular_of_critical ha hb hc (Or.inl hmax)

private theorem angleSum_le_and_eq_iff :
    (∀ p ∈ angleSimplex, angleSum p ≤ 3 * lobachevsky (π / 3)) ∧
      ∀ p ∈ angleSimplex, angleSum p = 3 * lobachevsky (π / 3) ↔ p = (π / 3, π / 3) := by
  obtain ⟨m, hm, hmax⟩ := isCompact_angleSimplex.exists_isMaxOn
    ⟨(0, 0), by simp [angleSimplex, pi_pos.le]⟩ continuous_angleSum.continuousOn
  have hmax' : ∀ q ∈ angleSimplex, angleSum q ≤ angleSum m := fun q hq ↦ hmax hq
  rw [maximizer_eq hm hmax', angleSum_regular] at hmax'
  refine ⟨hmax', fun p hp ↦ ⟨fun heq ↦ maximizer_eq hp fun q hq ↦ ?_, ?_⟩⟩
  · rw [heq]
    exact hmax' q hq
  · rintro rfl
    exact angleSum_regular

private theorem angleSum_pos {p : ℝ × ℝ} (ha : 0 < p.1) (hb : 0 < p.2) (hc : 0 < π - p.1 - p.2) :
    0 < angleSum p := by
  have hpi := pi_pos
  obtain ⟨m, hm, hmin⟩ := isCompact_angleSimplex.exists_isMinOn
    ⟨(0, 0), by simp [angleSimplex, pi_pos.le]⟩ continuous_angleSum.continuousOn
  have hmin' : ∀ q ∈ angleSimplex, angleSum m ≤ angleSum q := fun q hq ↦ hmin hq
  have hp : p ∈ angleSimplex := ⟨ha.le, hb.le, by linarith⟩
  by_contra hneg
  push Not at hneg
  -- an interior minimizer with value `≤ 0` would be the equilateral point
  have key : ∀ r : ℝ × ℝ, 0 < r.1 → 0 < r.2 → 0 < π - r.1 - r.2 →
      (∀ q ∈ angleSimplex, angleSum r ≤ angleSum q) → False := by
    intro r h1 h2 h3 hr
    have hval : angleSum r ≤ 0 := (hr p hp).trans hneg
    rw [eq_regular_of_critical h1 h2 h3 (Or.inr hr), angleSum_regular] at hval
    linarith [lobachevsky_pi_div_three_pos]
  obtain ⟨h1, h2, h3⟩ := hm
  have hb0 : (m.1 = 0 ∨ m.2 = 0 ∨ m.1 + m.2 = π) → False := fun hbd ↦ by
    have h0 : angleSum m = 0 := angleSum_boundary hbd
    exact key p ha hb hc fun q hq ↦ by linarith [hmin' q hq]
  rcases eq_or_lt_of_le h1 with e | m1
  · exact hb0 (Or.inl e.symm)
  rcases eq_or_lt_of_le h2 with e | m2
  · exact hb0 (Or.inr (Or.inl e.symm))
  rcases eq_or_lt_of_le h3 with e | m3
  · exact hb0 (Or.inr (Or.inr e))
  exact key m m1 m2 (by linarith) hmin'

/-- For nonnegative angles `α, β, γ` with `α + β + γ = π`, the Lobachevsky function satisfies
`Л(α) + Л(β) + Л(γ) ≤ 3 Л(π/3)`. -/
theorem lobachevsky_add_lobachevsky_add_lobachevsky_le {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (h : α + β + γ = π) :
    lobachevsky α + lobachevsky β + lobachevsky γ ≤ 3 * lobachevsky (π / 3) := by
  have := angleSum_le_and_eq_iff.1 (α, β) ⟨hα, hβ, by linarith⟩
  simpa [angleSum, show π - α - β = γ by linarith] using this

/-- For nonnegative angles `α, β, γ` with `α + β + γ = π`, the equality
`Л(α) + Л(β) + Л(γ) = 3 Л(π/3)` for the Lobachevsky function holds if and only if
`α = β = γ = π/3`. -/
theorem lobachevsky_add_lobachevsky_add_lobachevsky_eq_iff {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (h : α + β + γ = π) :
    lobachevsky α + lobachevsky β + lobachevsky γ = 3 * lobachevsky (π / 3) ↔
      α = π / 3 ∧ β = π / 3 ∧ γ = π / 3 := by
  have := angleSum_le_and_eq_iff.2 (α, β) ⟨hα, hβ, by linarith⟩
  simp only [angleSum, show π - α - β = γ by linarith, Prod.mk.injEq] at this
  rw [this]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, by linarith⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩

/-- For positive angles `α, β, γ` with `α + β + γ = π`, the Lobachevsky function satisfies
`Л(α) + Л(β) + Л(γ) > 0`. -/
theorem lobachevsky_add_lobachevsky_add_lobachevsky_pos {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (h : α + β + γ = π) : 0 < lobachevsky α + lobachevsky β + lobachevsky γ := by
  have := angleSum_pos (p := (α, β)) hα hβ (by simp; linarith)
  simpa [angleSum, show π - α - β = γ by linarith] using this

/-- The values of `Л(α) + Л(β) + Л(γ)`, for the Lobachevsky function `Л` and positive angles
`α, β, γ` with `α + β + γ = π`, are exactly the numbers in `(0, 3 Л(π/3)]`. -/
theorem setOf_lobachevsky_add_lobachevsky_add_lobachevsky_eq_Ioc :
    {v | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = π ∧
      v = lobachevsky α + lobachevsky β + lobachevsky γ} = Ioc 0 (3 * lobachevsky (π / 3)) := by
  have hpi := pi_pos
  ext v
  constructor
  · rintro ⟨α, β, γ, ha, hb, hc, hs, rfl⟩
    exact ⟨lobachevsky_add_lobachevsky_add_lobachevsky_pos ha hb hc hs,
      lobachevsky_add_lobachevsky_add_lobachevsky_le ha.le hb.le hc.le hs⟩
  · rintro ⟨hv0, hv1⟩
    set g : ℝ → ℝ := fun t ↦ angleSum (t * (π / 3), t * (π / 3)) with hg
    have hgc : Continuous g := continuous_angleSum.comp (by fun_prop)
    have g0 : g 0 = 0 := by
      simp only [hg, zero_mul]
      exact angleSum_boundary (Or.inl rfl)
    have g1 : g 1 = 3 * lobachevsky (π / 3) := by
      simp only [hg, one_mul]
      exact angleSum_regular
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn
      (show v ∈ Icc (g 0) (g 1) by rw [g0, g1]; exact ⟨hv0.le, hv1⟩)
    have htpos : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ by
      rw [← h, g0] at hgt
      linarith
    refine ⟨t * (π / 3), t * (π / 3), π - t * (π / 3) - t * (π / 3), by positivity, by positivity,
      by nlinarith [ht.2], by ring, ?_⟩
    rw [← hgt]
    rfl

end AngleSum

/-! ### The Fourier series -/

section Fourier

open MathlibExt.Analysis.Ramanujan.Part1Ch9.Entry13Bernoulligen

/-- The terms `sin (2 n θ) / (2 n²)`, `n ≥ 1`, of the Fourier series of the Lobachevsky
function. -/
private noncomputable def fourierTerm (θ : ℝ) (n : ℕ) : ℝ :=
  sin (2 * (n + 1) * θ) / (n + 1) ^ 2 / 2

private theorem fourierTerm_eq (θ : ℝ) (n : ℕ) :
    fourierTerm θ n = chapter9ClausenTerm 2 (2 * θ) n / 2 := by
  simp only [fourierTerm, chapter9ClausenTerm, even_two, ite_true]
  push_cast
  ring_nf

private theorem norm_fourierTerm_le (θ : ℝ) (n : ℕ) :
    ‖fourierTerm θ n‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 / 2 := by
  rw [fourierTerm_eq, norm_div, Real.norm_two]
  exact div_le_div_of_nonneg_right (chapter9ClausenTerm_norm_bound 2 (2 * θ) n) zero_le_two

private theorem summable_bound :
    Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 / 2 :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).div_const 2

private theorem summable_fourierTerm (θ : ℝ) : Summable (fourierTerm θ) :=
  Summable.of_norm_bounded summable_bound (norm_fourierTerm_le θ)

/-- The sum `½ ∑ sin (2 n θ) / n²` of the Fourier series. -/
private noncomputable def fourierSum (θ : ℝ) : ℝ := ∑' n, fourierTerm θ n

private theorem fourierSum_eq (θ : ℝ) : fourierSum θ = chapter9Clausen 2 (2 * θ) / 2 := by
  simp only [fourierSum, fourierTerm_eq, chapter9Clausen, two_ne_zero, ite_false,
    OfNat.ofNat_ne_one, tsum_div_const]

private theorem continuous_fourierSum : Continuous fourierSum :=
  continuous_tsum (fun n ↦ by unfold fourierTerm; fun_prop) summable_bound
    fun n θ ↦ norm_fourierTerm_le θ n

private theorem fourierSum_zero : fourierSum 0 = 0 := by
  simp [fourierSum, fourierTerm]

private theorem fourierSum_add_pi (θ : ℝ) : fourierSum (θ + π) = fourierSum θ := by
  simp only [fourierSum, fourierTerm]
  congr 1
  funext n
  rw [show 2 * ((n : ℝ) + 1) * (θ + π) = 2 * ((n : ℝ) + 1) * θ + ((n + 1 : ℕ) : ℤ) * (2 * π) by
    push_cast; ring, sin_add_int_mul_two_pi]

/-- On `(0, π)`, the Fourier sum is `θ · (-log |2 sin θ|) + ½ ∫₀^{2θ} (u/2) cot (u/2) du`. -/
private theorem fourierSum_eq_on {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    fourierSum θ = θ * -log |2 * sin θ| +
      (∫ u in (0 : ℝ)..2 * θ, chapter9Entry13Integrand 1 u) / 2 := by
  have hx0 : 2 * θ ≠ 0 := by positivity
  have hx : |2 * θ| < 2 * π := by rw [abs_of_pos (by positivity)]; linarith
  have h := (ramanujan_part1_ch9_entry13_bernoulligen 1 (2 * θ) le_rfl hx0 hx).2.2.2
  simp only [Nat.cast_one, one_mul, cos_pi_div_two, zero_mul, zero_sub, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.factorial, Nat.sub_self, Nat.sub_zero, pow_one,
    pow_zero] at h
  rw [fourierSum_eq]
  have hc1 : chapter9Clausen 1 (2 * θ) = -log |2 * sin θ| := by
    simp [chapter9Clausen, show 2 * θ / 2 = θ by ring]
  rw [h, ← hc1]
  norm_num
  ring

private theorem hasDerivAt_fourierSum {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    HasDerivAt fourierSum (-log |2 * sin θ|) θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  -- the right-hand side of `fourierSum_eq_on` and its derivative
  set R : ℝ → ℝ := fun t ↦ t * -log |2 * sin t| +
    (∫ u in (0 : ℝ)..2 * t, chapter9Entry13Integrand 1 u) / 2 with hR
  have heq : fourierSum =ᶠ[𝓝 θ] R := by
    filter_upwards [Ioo_mem_nhds h0 hπ] with t ht
    exact fourierSum_eq_on ht.1 ht.2
  have hlog : HasDerivAt (fun t ↦ log |2 * sin t|) (cos θ / sin θ) θ := by
    have h1 : HasDerivAt (fun t ↦ 2 * sin t) (2 * cos θ) θ := (hasDerivAt_sin θ).const_mul 2
    have h2 : HasDerivAt (fun t ↦ log (2 * sin t)) (cos θ / sin θ) θ := by
      convert h1.log (by positivity) using 1
      field_simp
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_sin.continuousAt.const_mul 2).eventually
      (lt_mem_nhds (by positivity : (0 : ℝ) < 2 * sin θ))] with t ht
    rw [abs_of_pos ht]
  -- the integral term
  have hx0 : 2 * θ ≠ 0 := by positivity
  have hx : |2 * θ| < 2 * π := by rw [abs_of_pos (by positivity)]; linarith
  have hint := (ramanujan_part1_ch9_entry13_bernoulligen 1 (2 * θ) le_rfl hx0 hx).1
  have hmeas : Measurable (chapter9Entry13Integrand 1) := by
    unfold chapter9Entry13Integrand
    fun_prop
  have hcont : ContinuousAt (chapter9Entry13Integrand 1) (2 * θ) := by
    unfold chapter9Entry13Integrand
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    rw [show 2 * θ / 2 = θ by ring]
    exact hs.ne'
  have hI : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, chapter9Entry13Integrand 1 u)
      (chapter9Entry13Integrand 1 (2 * θ)) (2 * θ) :=
    intervalIntegral.integral_hasDerivAt_right hint
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont
  have hI2 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..2 * t, chapter9Entry13Integrand 1 u)
      (chapter9Entry13Integrand 1 (2 * θ) * 2) θ :=
    hI.comp θ ((hasDerivAt_id θ).const_mul 2 |>.congr_deriv (by simp))
  have hRd := ((hasDerivAt_id θ).mul hlog.neg).add (hI2.div_const 2)
  refine (hRd.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [chapter9Entry13Integrand, pow_one, show 2 * θ / 2 = θ by ring, id, Pi.neg_apply]
  field_simp
  ring

private theorem fourierSum_eq_lobachevsky (θ : ℝ) : fourierSum θ = lobachevsky θ := by
  have hper : Function.Periodic (fun t ↦ fourierSum t - lobachevsky t) π := fun t ↦ by
    simp only [fourierSum_add_pi, lobachevsky_add_pi]
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ pi_pos θ
  have h := eq_lobachevsky_of_hasDerivAt fourierSum_zero continuous_fourierSum.continuousOn
    (fun t ht ↦ hasDerivAt_fourierSum ht.1 ht.2) hy.1 hy.2.le
  have : fourierSum θ - lobachevsky θ = 0 := by
    rw [hxy]
    simp [h]
  linarith

/-- The Lobachevsky function is half the Clausen function `θ ↦ ∑_{n ≥ 1} sin (n θ) / n²` at `2θ`:
`Л(θ) = chapter9Clausen 2 (2θ) / 2`. -/
theorem lobachevsky_eq_chapter9Clausen (θ : ℝ) :
    lobachevsky θ =
      MathlibExt.Analysis.Ramanujan.Part1Ch9.Entry13Bernoulligen.chapter9Clausen 2 (2 * θ) / 2 := by
  rw [← fourierSum_eq_lobachevsky, fourierSum_eq]

/-- **The Fourier series of the Lobachevsky function.** For every real `θ`,
`Л(θ) = ½ ∑_{n ≥ 1} sin (2 n θ) / n²`. -/
theorem hasSum_lobachevsky (θ : ℝ) :
    HasSum (fun n : ℕ ↦ sin (2 * (n + 1) * θ) / (n + 1) ^ 2 / 2) (lobachevsky θ) := by
  rw [← fourierSum_eq_lobachevsky]
  exact (summable_fourierTerm θ).hasSum

end Fourier

end Real
