/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Transfer of Schrödinger data across a constant potential

## i. Overview

Two Wronskians are constant on each open interval. Continuity extends them to both
interfaces, without requiring a second derivative at either interface.
-/

open Set

namespace FiniteSquareWell

private theorem const_on_closure {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {f : ℝ → ℂ} (hf : Continuous f) (hd : ∀ x ∈ s, HasDerivAt f 0 x)
    {t x : ℝ} (ht : t ∈ closure s) (hx : x ∈ closure s) : f x = f t := by
  obtain ⟨c, h⟩ := hs.exists_is_const_of_deriv_eq_zero hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun _ hx => (hd _ hx).deriv)
  have he : EqOn f (fun _ => c) s := h
  exact ((he.closure hf continuous_const) hx).trans ((he.closure hf continuous_const) ht).symm

private theorem transfer {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {u v C S : ℝ → ℂ} {w : ℂ} {t x : ℝ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y) (hdv : ∀ y ∈ s, HasDerivAt v (w * u y) y)
    (hC : ∀ y, HasDerivAt C (w * S y) y) (hS : ∀ y, HasDerivAt S (C y) y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) (hc₀ : C t = 1) (hs₀ : S t = 0)
    (hdet : C x ^ 2 - w * S x ^ 2 = 1) :
    u x = u t * C x + v t * S x ∧ v x = u t * w * S x + v t * C x := by
  have hc' : Continuous C := continuous_iff_continuousAt.mpr fun y => (hC y).continuousAt
  have hs' : Continuous S := continuous_iff_continuousAt.mpr fun y => (hS y).continuousAt
  have hA : u x * C x - v x * S x = u t := by
    have hd (y : ℝ) (hy : y ∈ s) :
        HasDerivAt (fun r => u r * C r - v r * S r) 0 y := by
      convert ((hdu y hy).mul (hC y)).sub ((hdv y hy).mul (hS y)) using 1
      ring
    simpa only [Pi.sub_apply, Pi.mul_apply, hc₀, hs₀, mul_one, mul_zero, sub_zero] using
      const_on_closure hs hc ((hu.mul hc').sub (hv.mul hs')) hd ht hx
  have hB : v x * C x - w * (u x * S x) = v t := by
    have hd (y : ℝ) (hy : y ∈ s) :
        HasDerivAt (fun r => v r * C r - w * (u r * S r)) 0 y := by
      convert ((hdv y hy).mul (hC y)).sub (((hdu y hy).mul (hS y)).const_mul w) using 1
      ring
    simpa only [Pi.sub_apply, Pi.mul_apply, hc₀, hs₀, mul_one, mul_zero, sub_zero] using
      const_on_closure hs hc ((hv.mul hc').sub (continuous_const.mul (hu.mul hs'))) hd ht hx
  rw [← hA, ← hB]
  constructor
  · linear_combination -(u x) * hdet
  · linear_combination -(v x) * hdet

/-- Across a constant oscillatory region, a solution of `u'' = -k²u` and its derivative
are obtained from their values at any other point of the closed region by the sine–cosine
transfer matrix. Only the open region is required to satisfy the differential equation.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, §16-5, https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S5. -/
public theorem oscillatory_transfer {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {k t x : ℝ} (hk : k ≠ 0) {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y)
    (hdv : ∀ y ∈ s, HasDerivAt v (-(k : ℂ) ^ 2 * u y) y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) :
    u x = u t * Real.cos (k * (x - t)) + v t * (Real.sin (k * (x - t)) / k : ℝ) ∧
    v x = u t * (-k * Real.sin (k * (x - t)) : ℝ) + v t * Real.cos (k * (x - t)) := by
  let C := fun r : ℝ => (Real.cos (k * (r - t)) : ℂ)
  let S := fun r : ℝ => ((Real.sin (k * (r - t)) / k : ℝ) : ℂ)
  have hlin (y : ℝ) : HasDerivAt (fun r => k * (r - t)) k y := by
    simpa using ((hasDerivAt_id y).sub_const t).const_mul k
  have hC (y : ℝ) : HasDerivAt C (-(k : ℂ) ^ 2 * S y) y := by
    convert ((hlin y).cos.ofReal_comp) using 1
    dsimp [S]
    push_cast
    field_simp [hk]
  have hS (y : ℝ) : HasDerivAt S (C y) y := by
    simpa [S, C, hk] using (((hlin y).sin.div_const k).ofReal_comp)
  have hdet : C x ^ 2 - (-(k : ℂ) ^ 2) * S x ^ 2 = 1 := by
    dsimp [C, S]
    norm_cast
    field_simp [hk]
    nlinarith [Real.sin_sq_add_cos_sq (k * (x - t))]
  obtain ⟨h₁, h₂⟩ := transfer hs hc hu hv hdu hdv hC hS ht hx
    (by simp [C]) (by simp [S]) hdet
  refine ⟨h₁, h₂.trans ?_⟩
  dsimp [S, C]
  push_cast
  field_simp [hk]

/-- In an exponential region satisfying `u'' = k²u`, the value and first derivative
propagate by the hyperbolic sine–cosine matrix, including the limiting data at interfaces.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, §16-5, https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S5. -/
public theorem exponential_transfer {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {k t x : ℝ} (hk : k ≠ 0) {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y)
    (hdv : ∀ y ∈ s, HasDerivAt v ((k : ℂ) ^ 2 * u y) y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) :
    u x = u t * Real.cosh (k * (x - t)) + v t * (Real.sinh (k * (x - t)) / k : ℝ) ∧
    v x = u t * (k * Real.sinh (k * (x - t)) : ℝ) + v t * Real.cosh (k * (x - t)) := by
  let C := fun r : ℝ => (Real.cosh (k * (r - t)) : ℂ)
  let S := fun r : ℝ => ((Real.sinh (k * (r - t)) / k : ℝ) : ℂ)
  have hlin (y : ℝ) : HasDerivAt (fun r => k * (r - t)) k y := by
    simpa using ((hasDerivAt_id y).sub_const t).const_mul k
  have hC (y : ℝ) : HasDerivAt C ((k : ℂ) ^ 2 * S y) y := by
    convert ((hlin y).cosh.ofReal_comp) using 1
    dsimp [S]
    push_cast
    field_simp [hk]
  have hS (y : ℝ) : HasDerivAt S (C y) y := by
    simpa [S, C, hk] using (((hlin y).sinh.div_const k).ofReal_comp)
  have hdet : C x ^ 2 - (k : ℂ) ^ 2 * S x ^ 2 = 1 := by
    dsimp [C, S]
    norm_cast
    field_simp [hk]
    nlinarith [Real.cosh_sq_sub_sinh_sq (k * (x - t))]
  obtain ⟨h₁, h₂⟩ := transfer hs hc hu hv hdu hdv hC hS ht hx
    (by simp [C]) (by simp [S]) hdet
  refine ⟨h₁, h₂.trans ?_⟩
  dsimp [S, C]
  push_cast
  field_simp [hk]

/-- In a threshold region where `u'' = 0`, the solution is affine and the derivative
is constant, up to either interface.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, §16-5, https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S5. -/
public theorem affine_transfer {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {t x : ℝ} {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y) (hdv : ∀ y ∈ s, HasDerivAt v 0 y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) :
    u x = u t + v t * (x - t : ℝ) ∧ v x = v t := by
  have h := transfer (w := 0) (C := fun _ => 1) (S := fun r => ((r - t : ℝ) : ℂ))
    hs hc hu hv hdu (by simpa using hdv) (by intro y; simpa using hasDerivAt_const y (1 : ℂ))
    (fun y => by simpa using ((hasDerivAt_id y).sub_const t).ofReal_comp)
    ht hx rfl (by simp) (by simp)
  simpa using h

end FiniteSquareWell
