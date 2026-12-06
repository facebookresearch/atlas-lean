/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical dispersion of the leapfrog oscillator

## i. Overview

Eliminating the staggered velocities gives a scalar recurrence for the positions.
In the open stability interval, matching its first two values gives an exact
cosine orbit. The phase increment exceeds that of the continuous oscillator.

## ii. Error bounds

Near zero we bound the derivative of the arcsine residual by rationalizing it,
then apply the mean value theorem. Away from zero we instead use the boundedness
of arcsine to control the leading-order phase error uniformly up to the stability
boundary.

## iii. References

* [Feynman, Leighton and Sands, *The Feynman Lectures on Physics*, Vol. I,
  §9-6, Eq. (9.16)](https://www.feynmanlectures.caltech.edu/I_09.html#Ch9-S6):
  the staggered update for the oscillator.
* Hairer, Lubich and Wanner, *Geometric numerical integration illustrated by the
  Störmer–Verlet method*, Acta Numerica 12 (2003), Example 3.4: the harmonic
  oscillator propagator and its characteristic polynomial.
-/

open Asymptotics Filter Topology Set Real

namespace WantedExt.Physics

private lemma position_recurrence {ω h : ℝ} {x v : ℕ → ℝ}
    (hx : ∀ n, x (n + 1) = x n + h * v n)
    (hv : ∀ n, v (n + 1) = v n - h * ω ^ 2 * x (n + 1)) (n : ℕ) :
    x (n + 2) = (2 - ω ^ 2 * h ^ 2) * x (n + 1) - x n := by
  calc
    x (n + 2) = x (n + 1) + h * (v n - h * ω ^ 2 * x (n + 1)) := by
      rw [hx (n + 1), hv n]
    _ = (2 - ω ^ 2 * h ^ 2) * x (n + 1) - x n := by
      linear_combination -(hx n)

private lemma phase_representation {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (x : ℕ → ℝ)
    (hx : ∀ n, x (n + 2) = 2 * cos θ * x (n + 1) - x n) :
    ∃ A φ : ℝ, ∀ n : ℕ, x n = A * cos (n * θ + φ) := by
  let a := x 0
  let b := (x 1 - a * cos θ) / sin θ
  let z : ℂ := ⟨a, -b⟩
  let y := fun n : ℕ => ‖z‖ * cos (n * θ + z.arg)
  have hsin : sin θ ≠ 0 := (sin_pos_of_mem_Ioo hθ).ne'
  have h0 : x 0 = y 0 := by
    simp [y, z, a]
  have h1 : x 1 = y 1 := by
    have hcos : ‖z‖ * cos z.arg = a := Complex.norm_mul_cos_arg z
    have hsin' : ‖z‖ * sin z.arg = -b := Complex.norm_mul_sin_arg z
    have hb : b * sin θ = x 1 - a * cos θ := div_mul_cancel₀ _ hsin
    simp only [y, Nat.cast_one, one_mul, cos_add, mul_sub]
    calc
      x 1 = a * cos θ + b * sin θ := by linarith only [hb]
      _ = ‖z‖ * (cos θ * cos z.arg) - ‖z‖ * (sin θ * sin z.arg) := by
        rw [← hcos, ← neg_neg b, ← hsin']; ring
  have hy (n : ℕ) : y (n + 2) = 2 * cos θ * y (n + 1) - y n := by
    have hplus : ((n + 2 : ℕ) : ℝ) * θ + z.arg = (n + 1 : ℕ) * θ + z.arg + θ := by
      push_cast; ring
    have hminus : (n : ℝ) * θ + z.arg = (n + 1 : ℕ) * θ + z.arg - θ := by
      push_cast; ring
    simp only [y]
    rw [hplus, hminus, cos_add, cos_sub]
    ring
  refine ⟨‖z‖, z.arg, fun n => ?_⟩
  change x n = y n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ihn ihn' => rw [hx n, hy n, ihn, ihn']

/-- Residual after subtracting the terms through degree five from `2 * arcsin (u / 2)`. -/
private noncomputable def arcsinResidual (u : ℝ) : ℝ :=
  2 * arcsin (u / 2) - u - u ^ 3 / 24 - 3 * u ^ 5 / 640

private lemma hasDerivAt_arcsinResidual {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    HasDerivAt arcsinResidual (1 / √(1 - (s / 2) ^ 2) - (1 + s ^ 2 / 8 + 3 * s ^ 4 / 128)) s := by
  have ha := (hasDerivAt_arcsin (x := s / 2) (by linarith) (by linarith)).comp s
    ((hasDerivAt_id s).div_const 2)
  have hb := (ha.const_mul 2).sub (hasDerivAt_id s)
  have hc := hb.sub (((hasDerivAt_id s).fun_pow 3).div_const 24)
  convert hc.sub ((((hasDerivAt_id s).fun_pow 5).const_mul 3).div_const 640) using 1
  · rfl
  · norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one]
    ring

private lemma arcsinResidual_deriv_bound {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    |1 / √(1 - (s / 2) ^ 2) - (1 + s ^ 2 / 8 + 3 * s ^ 4 / 128)| ≤ s ^ 6 / 32 := by
  let t := (s / 2) ^ 2
  let p := 1 + t / 2 + 3 * t ^ 2 / 8
  let r := √(1 - t)
  have ht₀ : 0 ≤ t := sq_nonneg _
  have ht₁ : t ≤ 1 / 4 := by
    dsimp [t]
    nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hs₁)]
  have hr_sq : r ^ 2 = 1 - t := sq_sqrt (by linarith)
  have hr : 1 / 2 ≤ r := by
    nlinarith [sqrt_nonneg (1 - t), sq_nonneg (r - 1 / 2)]
  have hr₀ : 0 < r := by linarith
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let d := r * (1 + p * r)
  have hd : 1 / 2 ≤ d := by
    dsimp [d]
    nlinarith only [hr, mul_nonneg hp (sq_nonneg r)]
  have hd₀ : 0 < d := by linarith
  have hnum : 1 - (p * r) ^ 2 = 5 * t ^ 3 / 8 + 15 * t ^ 4 / 64 + 9 * t ^ 5 / 64 := by
    rw [mul_pow, hr_sq]
    dsimp [p]
    ring
  have hrat : 1 / r - p = (1 - (p * r) ^ 2) / d := by
    dsimp [d]
    have hne : 1 + p * r ≠ 0 := by positivity
    field_simp
    ring
  have h4 : t ^ 4 ≤ t ^ 3 := by
    nlinarith only [mul_nonneg (pow_nonneg ht₀ 3) (show 0 ≤ 1 - t by linarith)]
  have h5 : t ^ 5 ≤ t ^ 4 := by
    nlinarith only [mul_nonneg (pow_nonneg ht₀ 4) (show 0 ≤ 1 - t by linarith)]
  have hcoeff : 1 + s ^ 2 / 8 + 3 * s ^ 4 / 128 = p := by dsimp [p, t]; ring
  rw [hcoeff]
  change |1 / r - p| ≤ s ^ 6 / 32
  rw [hrat, hnum, abs_of_nonneg (by positivity), div_le_iff₀ hd₀]
  calc
    5 * t ^ 3 / 8 + 15 * t ^ 4 / 64 + 9 * t ^ 5 / 64 ≤ t ^ 3 := by linarith only [h4, h5]
    _ = s ^ 6 / 32 * (1 / 2) := by dsimp [t]; ring
    _ ≤ s ^ 6 / 32 * d := mul_le_mul_of_nonneg_left hd (by positivity)

private lemma arcsinResidual_bound {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1) :
    |arcsinResidual u| ≤ u ^ 7 / 32 := by
  have hcont : Continuous arcsinResidual := by
    unfold arcsinResidual
    have ha := (continuous_arcsin.comp (continuous_id.div_const 2)).const_mul 2
    exact ((ha.sub continuous_id).sub ((continuous_id.pow 3).div_const 24)).sub
      (((continuous_id.pow 5).const_mul 3).div_const 640)
  obtain ⟨s, hs, hderiv⟩ := exists_hasDerivAt_eq_slope arcsinResidual
    (fun s => 1 / √(1 - (s / 2) ^ 2) - (1 + s ^ 2 / 8 + 3 * s ^ 4 / 128))
    hu₀ hcont.continuousOn (fun s hs => hasDerivAt_arcsinResidual hs.1.le (hs.2.le.trans hu₁))
  have hzero : arcsinResidual 0 = 0 := by norm_num [arcsinResidual]
  rw [hzero, sub_zero, sub_zero] at hderiv
  have hslope := arcsinResidual_deriv_bound hs.1.le (hs.2.le.trans hu₁)
  rw [hderiv, abs_div, abs_of_pos hu₀, div_le_iff₀ hu₀] at hslope
  calc
    |arcsinResidual u| ≤ s ^ 6 / 32 * u := hslope
    _ ≤ u ^ 6 / 32 * u := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.1.le hs.2.le _) (by norm_num)) hu₀.le
    _ = u ^ 7 / 32 := by ring

private lemma frequencyRatio_isBigO :
    ((fun u : ℝ => 2 * arcsin (u / 2) / u - (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640)) =O[𝓝[>] 0]
      fun u : ℝ => u ^ 6) := by
  refine isBigO_iff.mpr ⟨1 / 32, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  have heq : 2 * arcsin (u / 2) / u - (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640) =
      arcsinResidual u / u := by
    unfold arcsinResidual
    field_simp [hu.1.ne']
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_div, abs_of_pos hu.1,
    abs_of_nonneg (pow_nonneg hu.1.le _), div_le_iff₀ hu.1]
  calc
    |arcsinResidual u| ≤ u ^ 7 / 32 := arcsinResidual_bound hu.1 hu.2.le
    _ = 1 / 32 * u ^ 6 * u := by ring

private lemma phaseIncrement_bound {u : ℝ} (hu₀ : 0 < u) (hu₂ : u < 2) :
    |2 * arcsin (u / 2) - u - u ^ 3 / 24| ≤ (π + 3) * u ^ 5 := by
  rcases le_or_gt u 1 with hu₁ | hu₁
  · have hu7 : u ^ 7 ≤ u ^ 5 := by
      calc
        u ^ 7 = u ^ 5 * u ^ 2 := by ring
        _ ≤ u ^ 5 * 1 := by gcongr; exact pow_le_one₀ hu₀.le hu₁
        _ = u ^ 5 := mul_one _
    have heq : 2 * arcsin (u / 2) - u - u ^ 3 / 24 = arcsinResidual u + 3 * u ^ 5 / 640 := by
      unfold arcsinResidual
      ring
    rw [heq]
    calc
      |arcsinResidual u + 3 * u ^ 5 / 640| ≤ |arcsinResidual u| + |3 * u ^ 5 / 640| :=
        abs_add_le _ _
      _ ≤ (π + 3) * u ^ 5 := by
        rw [abs_of_nonneg (show 0 ≤ 3 * u ^ 5 / 640 by positivity)]
        nlinarith only [arcsinResidual_bound hu₀ hu₁, hu7, pow_nonneg hu₀.le 5,
          mul_nonneg pi_pos.le (pow_nonneg hu₀.le 5)]
  · have hu3 : u ^ 3 ≤ 8 := by
      calc
        u ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hu₀.le hu₂.le _
        _ = 8 := by norm_num
    have hpos : 0 ≤ arcsin (u / 2) := arcsin_nonneg.mpr (by positivity)
    have hbound : |2 * arcsin (u / 2) - u - u ^ 3 / 24| ≤ π + 3 := by
      refine abs_le.mpr ⟨by linarith [pi_pos], ?_⟩
      linarith [arcsin_le_pi_div_two (u / 2), pow_nonneg hu₀.le 3]
    calc
      _ ≤ π + 3 := hbound
      _ = (π + 3) * 1 := (mul_one _).symm
      _ ≤ (π + 3) * u ^ 5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hu₁.le) (by positivity)

/-- Let `ω > 0` and `h > 0` with `ω * h < 2`. The half-step (leapfrog) scheme for `x'' = -ω² x` is
`x (n + 1) = x n + h * v n` and `v (n + 1) = v n - h * ω ^ 2 * x (n + 1)` for `n ≥ 0`, where `v n`
is the velocity `v_{n + 1/2}`; the initial data `x 0` and `v 0 = v_{1/2}` are arbitrary reals. Put
`θ = 2 * arcsin (ω * h / 2)` and `ωₕ = θ / h`. Then:

* `θ ∈ (0, π)` and `cos θ = 1 - ω ^ 2 * h ^ 2 / 2`, and there are real `A` and `φ` with
  `x n = A * cos (n * θ + φ)` for all `n ≥ 0`;
* `ωₕ > ω`: the numerical solution runs ahead in phase;
* `2 * arcsin (u / 2) / u = 1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 + O (u ^ 6)` as `u → 0⁺`, which is
  `ωₕ = ω * (1 + (ω h) ^ 2 / 24 + 3 * (ω h) ^ 4 / 640 + O ((ω h) ^ 6))` for `u = ω * h`;
* after `N` steps, `T = N * h`, the accumulated phase advance `N * θ` exceeds the exact one
  `ω * T` by `(ωₕ - ω) * T = ω ^ 3 * h ^ 2 * T / 24 + O (ω ^ 5 * h ^ 4 * T)`, which is strictly
  positive for `N > 0` and zero for `N = 0`; this excess is not the absolute phase of the
  trajectory, which includes the initial phase `φ`. There is an absolute constant `C`
  in `|(ωₕ - ω) * T - ω ^ 3 * h ^ 2 * T / 24| ≤ C * ω ^ 5 * h ^ 4 * T`, valid for all `ω, h, N`
  with `0 < ω`, `0 < h`, `ω * h < 2`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Sections 9-6 and 9-7; L. Verlet, *Computer "Experiments" on Classical
Fluids. I.*, Physical Review 159 (1967), 98–103; E. Hairer, C. Lubich and G. Wanner, *Geometric
numerical integration illustrated by the Störmer–Verlet method*, Acta Numerica 12 (2003),
399–450. -/
public theorem leapfrog_dispersion {ω h : ℝ} (hω : 0 < ω) (hh : 0 < h)
    (hωh : ω * h < 2) (x v : ℕ → ℝ)
    (hx : ∀ n, x (n + 1) = x n + h * v n)
    (hv : ∀ n, v (n + 1) = v n - h * ω ^ 2 * x (n + 1)) :
    let θ : ℝ := 2 * arcsin (ω * h / 2)
    (θ ∈ Ioo 0 π ∧ cos θ = 1 - ω ^ 2 * h ^ 2 / 2 ∧
      ∃ A φ : ℝ, ∀ n : ℕ, x n = A * cos (n * θ + φ)) ∧
    ω < θ / h ∧
    ((fun u : ℝ => 2 * arcsin (u / 2) / u - (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640)) =O[𝓝[>] 0]
      fun u : ℝ => u ^ 6) ∧
    ∃ C : ℝ, ∀ (ω' h' : ℝ) (N : ℕ), 0 < ω' → 0 < h' → ω' * h' < 2 →
      |(2 * arcsin (ω' * h' / 2) / h' - ω') * (N * h') - ω' ^ 3 * h' ^ 2 * (N * h') / 24| ≤
        C * ω' ^ 5 * h' ^ 4 * (N * h') := by
  let a := arcsin (ω * h / 2)
  let θ := 2 * a
  have ha₀ : 0 < a := arcsin_pos.mpr (by positivity)
  have haπ : a < π / 2 := arcsin_lt_pi_div_two.mpr (by linarith)
  have hθ : θ ∈ Ioo 0 π := ⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith⟩
  have hsin : sin a = ω * h / 2 := sin_arcsin (by linarith [mul_pos hω hh]) (by linarith)
  have hcos : cos θ = 1 - ω ^ 2 * h ^ 2 / 2 := by
    change cos (2 * a) = _
    rw [cos_two_mul_eq_one_sub, hsin]
    ring
  have hphase := phase_representation hθ x fun n => by
    rw [position_recurrence hx hv n, hcos]
    ring
  have hadvance : ω < θ / h := by
    apply (lt_div_iff₀ hh).mpr
    dsimp [θ]
    linarith [sin_lt ha₀]
  refine ⟨⟨hθ, hcos, hphase⟩, hadvance, frequencyRatio_isBigO, π + 3, ?_⟩
  intro ω' h' N hω' hh' hωh'
  have hbound := phaseIncrement_bound (mul_pos hω' hh') hωh'
  have hcancel :
      (2 * arcsin (ω' * h' / 2) / h' - ω') * (N * h') - ω' ^ 3 * h' ^ 2 * (N * h') / 24 =
      (2 * arcsin (ω' * h' / 2) - ω' * h' - (ω' * h') ^ 3 / 24) * N := by
    field_simp [hh'.ne']
  rw [hcancel, abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ) from Nat.cast_nonneg N)]
  calc
    _ ≤ (π + 3) * (ω' * h') ^ 5 * N := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg N)
    _ = (π + 3) * ω' ^ 5 * h' ^ 4 * (N * h') := by ring

end WantedExt.Physics
