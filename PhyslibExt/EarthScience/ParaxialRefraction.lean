/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import PhyslibExt.EarthScience.SeismicRays
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Paraxial refraction at a spherical surface

In the paraxial limit, a spherical refracting surface of radius `R` between media of
indices `n₁` and `n₂` images an axial object at distance `s` to an image at distance `s'₀`
with `n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R`. The surface branch, the normal angle and the
outgoing Snell branch select the physical transmitted ray locally; differentiating them
at height `0` gives the slope limit `β 0 h / h → -P / n₂`, the axis intercept
`s'₀ = n₂ / P`, the transverse magnification `-n₁ s'₀ / (n₂ s)`, and the focal distances
`f' = n₂ R / (n₂ - n₁)` and `f = n₁ R / (n₂ - n₁)`.

## i. Overview

Light travels toward `+x`; the vertex is `(0, 0)` and the centre `(R, 0)` with `R ≠ 0`.
The indices are positive and unequal, and the axial object is at `(-s, 0)` with `s > 0`.
The proof differentiates the surface branch, the normal angle, the incidence angle and
the Snell branch at height `0`, turns the derivatives into slope limits, and reads off
the intercept, magnification and focal formulas. Local admissibility (angles strictly
between `-π / 2` and `π / 2`, no total internal reflection) follows from continuity at
height `0`, and the stationary-time Snell prerequisite is
`EarthScience.snell_from_stationary`.

## ii. Key results

- `WantedExt.Physics.sphericalSurfaceAbscissa`: the sphere branch through the vertex.
- `WantedExt.Physics.sphericalSurfaceNormalAngle`: the surface normal angle.
- `WantedExt.Physics.sphericalRefractionAngle`: the outgoing Snell branch.
- `WantedExt.Physics.paraxial_refraction_at_spherical_surface`: the paraxial imaging
  formula with transverse magnification and focal distances.

The proof machines are private: `tendsto_intercept` turns a slope limit into an
axis intercept, `sphere_identity` keeps the surface branch on the sphere,
`snell_beta0` and `snell_betaP` read Snell's law off the `arcsin` branches, and
`hasDerivAt_magnification` differentiates the image-plane height.

## iii. Table of contents

- A. Surface branch, normal angle and Snell branch
- B. Admissibility: the sphere identity and persistent bounds
- C. Paraxial refraction at a spherical surface

## iv. References

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
  Vol. I, New Millennium Edition, Basic Books, 2010, §§26-2, 26-3 and 27-2,
  https://www.feynmanlectures.caltech.edu/I_26.html and
  https://www.feynmanlectures.caltech.edu/I_27.html;
  University of Alberta, PHYS 130 (Fall 2010), Lecture 29, “Images by refraction on
  spherical surfaces”,
  https://sites.ualberta.ca/~pogosyan/teaching/PHYS_130/FALL_2010/lectures/lect29/lecture29.html.
-/

public section

open Filter Topology Real

namespace WantedExt.Physics

/-! ## A. Surface branch, normal angle and Snell branch -/

/-- The branch of the sphere with centre `(R, 0)` passing through the vertex `(0, 0)`. -/
public noncomputable def sphericalSurfaceAbscissa (R h : ℝ) : ℝ :=
  R * (1 - sqrt (1 - (h / R) ^ 2))

/-- Angle of the surface normal pointing toward positive axial coordinates near the vertex. -/
public noncomputable def sphericalSurfaceNormalAngle (R h : ℝ) : ℝ :=
  -arcsin (h / R)

/-- Outgoing Snell branch for an object at `(-s, y)` and surface height `h`.
It describes transmitted rays when the incidence and transmission angles are in
`(-π / 2, π / 2)` and the argument of `arcsin` has absolute value less than one. -/
public noncomputable def sphericalRefractionAngle (n₁ n₂ R s y h : ℝ) : ℝ :=
  let ν := sphericalSurfaceNormalAngle R h
  let α := arctan ((h - y) / (s + sphericalSurfaceAbscissa R h))
  ν + arcsin (n₁ / n₂ * sin (α - ν))

/-- A function vanishing at `0` has its slope limit given by its derivative there. -/
private theorem tendsto_slope_zero_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) :
    Tendsto (fun h => f h / h) (𝓝[≠] (0 : ℝ)) (𝓝 f') := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf
  simpa [slope_fun_def_field, hf0] using h

/-- A differentiable function vanishing at `0` tends to `0` there. -/
private theorem tendsto_zero_of_hasDerivAt_zero {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) : Tendsto f (𝓝 (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto f (𝓝 (0 : ℝ)) (𝓝 (f 0)) := hf.continuousAt
  simpa [hf0] using h

/-- The tangent is nonzero on `(-π / 2, π / 2)` away from `0`. -/
private theorem tan_ne_zero_of_abs {x : ℝ} (hx : |x| < π / 2) (hx0 : x ≠ 0) :
    tan x ≠ 0 := by
  rw [Real.tan_eq_sin_div_cos]
  have hI : x ∈ Set.Ioo (-(π / 2)) (π / 2) := Set.mem_Ioo.mpr (abs_lt.mp hx)
  have hcos : cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo hI)
  have hsin : sin x ≠ 0 := by
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have hmem : -x ∈ Set.Ioo 0 π :=
        Set.mem_Ioo.mpr ⟨by linarith, by linarith [Real.pi_pos, (abs_lt.mp hx).1]⟩
      have h2 : 0 < sin (-x) := Real.sin_pos_of_mem_Ioo hmem
      rw [Real.sin_neg] at h2
      have h3 : sin x < 0 := by linarith
      exact ne_of_lt h3
    · have hmem : x ∈ Set.Ioo 0 π :=
        Set.mem_Ioo.mpr ⟨hpos, by linarith [Real.pi_pos, (abs_lt.mp hx).2]⟩
      exact ne_of_gt (Real.sin_pos_of_mem_Ioo hmem)
  exact div_ne_zero hsin hcos

/-- The slope of `tan` at `0` tends to `1`. -/
private theorem tendsto_tan_slope : Tendsto (fun u => tan u / u) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hcos : cos (0 : ℝ) ≠ 0 := by rw [Real.cos_zero]; norm_num
  have htan : HasDerivAt tan 1 0 := by
    have h := Real.hasDerivAt_tan hcos
    simpa using h
  exact tendsto_slope_zero_of_hasDerivAt htan Real.tan_zero

/-- Axis intercepts from a slope limit: if `g h / h → L ≠ 0`, `g → 0` and `Xg → 0`,
then `Xg h - h / tan (g h) → 0 - L⁻¹`. -/
private theorem tendsto_intercept {Xg g : ℝ → ℝ} {L : ℝ}
    (hXg : Tendsto Xg (𝓝[≠] (0 : ℝ)) (𝓝 0))
    (hg0 : Tendsto g (𝓝 (0 : ℝ)) (𝓝 0))
    (hlim : Tendsto (fun h => g h / h) (𝓝[≠] (0 : ℝ)) (𝓝 L)) (hL : L ≠ 0) :
    Tendsto (fun h => Xg h - h / tan (g h)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 - L⁻¹)) := by
  have e_ne0 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), g h / h ≠ 0 := hlim.eventually (eventually_ne_nhds hL)
  have egne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), g h ≠ 0 :=
    e_ne0.mono fun h hne h0 => hne (by rw [h0, zero_div])
  have egmem : ∀ᶠ h in 𝓝[≠] (0 : ℝ), g h ∈ ({0}ᶜ : Set ℝ) := by
    simpa using egne
  have hgin : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
      (hg0.mono_left nhdsWithin_le_nhds) egmem
  have hcomp : Tendsto (fun h => tan (g h) / g h) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    tendsto_tan_slope.comp hgin
  have hprod : Tendsto (fun h => tan (g h) / h) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    have hmul := hcomp.mul hlim
    have eeq : (fun h => tan (g h) / g h * (g h / h)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun h => tan (g h) / h := by
      have emem : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ({0}ᶜ : Set ℝ) :=
        eventually_of_mem self_mem_nhdsWithin fun h hh => hh
      filter_upwards [egne, emem] with h hgne hh
      have hh0 : h ≠ 0 := by rwa [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
      have e1 : g h / g h = 1 := div_self hgne
      calc tan (g h) / g h * (g h / h) = tan (g h) / h * (g h / g h) := by ring
        _ = tan (g h) / h := by rw [e1, mul_one]
    have h2 : Tendsto (fun h => tan (g h) / g h * (g h / h)) (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
      simpa using hmul
    exact h2.congr' eeq
  have hinv : Tendsto (fun h => h / tan (g h)) (𝓝[≠] (0 : ℝ)) (𝓝 L⁻¹) := by
    have h0 := hprod.inv₀ hL
    have eeq : (fun h => (tan (g h) / h)⁻¹) =ᶠ[𝓝[≠] (0 : ℝ)] fun h => h / tan (g h) :=
      Filter.Eventually.of_forall fun h => inv_div _ _
    exact h0.congr' eeq
  exact hXg.sub hinv

/-- The axis intercept lies on the outgoing ray. -/
private theorem intercept_mem {Xh h T : ℝ} (hT : T ≠ 0) :
    h + (Xh - h / T - Xh) * T = 0 := by
  have e1 : Xh - h / T - Xh = -(h / T) := by ring
  have e : (Xh - h / T - Xh) * T = -h := by rw [e1, neg_mul, div_mul_cancel₀ _ hT]
  rw [e]
  ring

/-- The surface branch passes through the vertex. -/
private theorem X_zero {R : ℝ} : sphericalSurfaceAbscissa R 0 = 0 := by
  simp [sphericalSurfaceAbscissa]

/-- The normal angle vanishes at the vertex. -/
private theorem nu_zero {R : ℝ} : sphericalSurfaceNormalAngle R 0 = 0 := by
  simp [sphericalSurfaceNormalAngle, Real.arcsin_zero]

/-- The Snell-branch incidence angle vanishes on the axis. -/
private theorem alpha_inner_zero {R s : ℝ} :
    arctan ((0 - 0) / (s + sphericalSurfaceAbscissa R 0)) = 0 := by
  simp [X_zero, Real.arctan_zero]

/-- The axis incidence angle vanishes on the axis. -/
private theorem alpha_zero {R s : ℝ} :
    arctan ((0 : ℝ) / (s + sphericalSurfaceAbscissa R 0)) = 0 := by
  simp [X_zero, Real.arctan_zero]

/-- The incidence angle minus the normal angle vanishes on the axis. -/
private theorem u_zero {R s : ℝ} :
    arctan ((0 - 0) / (s + sphericalSurfaceAbscissa R 0)) -
      sphericalSurfaceNormalAngle R 0 = 0 := by
  rw [alpha_inner_zero, nu_zero, sub_zero]

/-- The outgoing Snell branch vanishes on the axis. -/
private theorem beta_zero {n₁ n₂ R s : ℝ} :
    sphericalRefractionAngle n₁ n₂ R s 0 0 = 0 := by
  simp only [sphericalRefractionAngle, alpha_zero, nu_zero, sub_zero, Real.sin_zero,
    mul_zero, Real.arcsin_zero, add_zero]

/-- The parallel-ray Snell branch vanishes on the axis. -/
private theorem betaP_zero {n₁ n₂ R : ℝ} :
    sphericalSurfaceNormalAngle R 0 +
      arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R 0)) = 0 := by
  simp [nu_zero, Real.sin_zero, Real.arcsin_zero]

/-- The Snell-branch `arcsin` argument vanishes on the axis. -/
private theorem beta_arg_zero {n₁ n₂ R s : ℝ} :
    (n₁ / n₂) * sin (arctan ((0 - 0) / (s + sphericalSurfaceAbscissa R 0)) -
      sphericalSurfaceNormalAngle R 0) = 0 := by
  rw [u_zero, Real.sin_zero, mul_zero]

/-- The parallel-ray `arcsin` argument vanishes on the axis. -/
private theorem betaP_arg_zero {n₁ n₂ R : ℝ} :
    (n₁ / n₂) * sin (-sphericalSurfaceNormalAngle R 0) = 0 := by
  simp [nu_zero, Real.sin_zero]

/-- The negated normal angle vanishes at the vertex. -/
private theorem neg_nu_zero {R : ℝ} : -sphericalSurfaceNormalAngle R 0 = 0 := by
  rw [nu_zero, neg_zero]

/-- Derivative of the normalized height. -/
private theorem hasDerivAt_div_R {R : ℝ} :
    HasDerivAt (fun h : ℝ => h / R) (1 / R) 0 :=
  (hasDerivAt_id' 0).div_const R

/-- The surface branch is flat at the vertex. -/
private theorem hasDerivAt_X {R : ℝ} (_hR : R ≠ 0) :
    HasDerivAt (sphericalSurfaceAbscissa R) 0 0 := by
  have hsq : HasDerivAt (fun h : ℝ => (h / R) ^ 2) 0 0 := by
    simpa [show (2 : ℕ) - 1 = 1 from rfl] using (hasDerivAt_div_R (R := R)).fun_pow 2
  have hsub : HasDerivAt (fun h : ℝ => 1 - (h / R) ^ 2) 0 0 := by
    simpa using hsq.const_sub 1
  have hsqrt : HasDerivAt (fun h : ℝ => sqrt (1 - (h / R) ^ 2)) 0 0 := by
    have e0 : ((0 : ℝ) / R) ^ 2 = 0 := by rw [zero_div]; norm_num
    have hne : (1 : ℝ) - (0 / R) ^ 2 ≠ 0 := by
      rw [e0]
      norm_num
    simpa using hsub.sqrt hne
  have hsub2 : HasDerivAt (fun h : ℝ => 1 - sqrt (1 - (h / R) ^ 2)) 0 0 := by
    simpa using hsqrt.const_sub 1
  have hder : R * (0 : ℝ) = 0 := mul_zero R
  have h := hsub2.const_mul R
  rw [hder] at h
  exact h

/-- The surface branch tends to `0` at the vertex. -/
private theorem tendsto_X {R : ℝ} (hR : R ≠ 0) :
    Tendsto (sphericalSurfaceAbscissa R) (𝓝 (0 : ℝ)) (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_zero (hasDerivAt_X hR) X_zero

/-- Derivative of the normal angle at the vertex. -/
private theorem hasDerivAt_nu {R : ℝ} (_hR : R ≠ 0) :
    HasDerivAt (sphericalSurfaceNormalAngle R) (-1 / R) 0 := by
  have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have h0 : (0 : ℝ) / R ≠ -1 := by rw [zero_div]; norm_num
  have h1 : (0 : ℝ) / R ≠ 1 := by rw [zero_div]; norm_num
  have hder : -(1 / sqrt (1 - ((0 : ℝ) / R) ^ 2) * (1 / R)) = -1 / R := by
    rw [zero_div, h00, sub_zero, Real.sqrt_one, div_one, one_mul]
    ring
  have h := ((Real.hasDerivAt_arcsin h0 h1).comp 0 hasDerivAt_div_R).neg
  rw [hder] at h
  exact h

/-- Derivative of the Snell-branch incidence angle at the vertex. -/
private theorem hasDerivAt_alpha0 {R s : ℝ} (hR : R ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun h => arctan ((h - 0) / (s + sphericalSurfaceAbscissa R h))) (1 / s) 0 := by
  have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hn : HasDerivAt (fun h : ℝ => h - 0) 1 0 := by
    simpa using (hasDerivAt_id' 0).sub_const 0
  have hd : HasDerivAt (fun h : ℝ => s + sphericalSurfaceAbscissa R h) 0 0 := by
    simpa using (hasDerivAt_const 0 s).fun_add (hasDerivAt_X hR)
  have hd0 : s + sphericalSurfaceAbscissa R 0 ≠ 0 := by rw [X_zero, add_zero]; exact hs
  have hder : (1 * (s + sphericalSurfaceAbscissa R 0) - ((0 : ℝ) - 0) * 0) /
      (s + sphericalSurfaceAbscissa R 0) ^ 2 = 1 / s := by
    rw [X_zero, add_zero]
    field_simp [hs]
    ring
  have hq : HasDerivAt (fun h : ℝ => (h - 0) / (s + sphericalSurfaceAbscissa R h)) (1 / s) 0 := by
    have h := hn.div hd hd0
    beta_reduce at h
    rw [hder] at h
    exact h
  have hq0 : ((0 : ℝ) - 0) / (s + sphericalSurfaceAbscissa R 0) = 0 := by
    rw [sub_zero, X_zero, add_zero]
    exact zero_div s
  have hder2 : 1 / (1 + (((0 : ℝ) - 0) / (s + sphericalSurfaceAbscissa R 0)) ^ 2) * (1 / s) =
      1 / s := by
    rw [hq0, h00]
    simp
  have h := hq.arctan
  beta_reduce at h
  rw [hder2] at h
  exact h

/-- Derivative of the outgoing Snell branch on the axis. -/
private theorem hasDerivAt_beta0 {n₁ n₂ R s : ℝ} (hR : R ≠ 0) (hs : s ≠ 0) (hn₂ : n₂ ≠ 0) :
    HasDerivAt (fun h => sphericalRefractionAngle n₁ n₂ R s 0 h)
      (-((n₂ - n₁) / R - n₁ / s) / n₂) 0 := by
  have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hu : HasDerivAt (fun h : ℝ => arctan ((h - 0) / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h) (1 / s - -1 / R) 0 := by
    simpa using (hasDerivAt_alpha0 hR hs).fun_sub (hasDerivAt_nu hR)
  have hsin : HasDerivAt (fun h : ℝ => sin (arctan ((h - 0) / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h)) (1 / s - -1 / R) 0 := by
    have hder : cos (arctan ((0 - 0) / (s + sphericalSurfaceAbscissa R 0)) -
        sphericalSurfaceNormalAngle R 0) * (1 / s - -1 / R) = 1 / s - -1 / R := by
      rw [u_zero, Real.cos_zero, one_mul]
    have h := hu.sin
    beta_reduce at h
    rw [hder] at h
    exact h
  have hmul : HasDerivAt (fun h : ℝ => (n₁ / n₂) * sin (arctan ((h - 0) /
      (s + sphericalSurfaceAbscissa R h)) - sphericalSurfaceNormalAngle R h))
      ((n₁ / n₂) * (1 / s - -1 / R)) 0 :=
    hsin.const_mul (n₁ / n₂)
  have h0 : (n₁ / n₂) * sin (arctan ((0 - 0) / (s + sphericalSurfaceAbscissa R 0)) -
      sphericalSurfaceNormalAngle R 0) ≠ -1 := by rw [beta_arg_zero]; norm_num
  have h1 : (n₁ / n₂) * sin (arctan ((0 - 0) / (s + sphericalSurfaceAbscissa R 0)) -
      sphericalSurfaceNormalAngle R 0) ≠ 1 := by rw [beta_arg_zero]; norm_num
  have harc : HasDerivAt (fun h : ℝ => arcsin ((n₁ / n₂) * sin (arctan ((h - 0) /
      (s + sphericalSurfaceAbscissa R h)) - sphericalSurfaceNormalAngle R h)))
      ((n₁ / n₂) * (1 / s - -1 / R)) 0 := by
    have hder : 1 / sqrt (1 - ((n₁ / n₂) * sin (arctan ((0 - 0) /
        (s + sphericalSurfaceAbscissa R 0)) - sphericalSurfaceNormalAngle R 0)) ^ 2) *
        ((n₁ / n₂) * (1 / s - -1 / R)) = (n₁ / n₂) * (1 / s - -1 / R) := by
      rw [beta_arg_zero, h00]
      simp [Real.sqrt_one]
    have h := (Real.hasDerivAt_arcsin h0 h1).comp 0 hmul
    rw [hder] at h
    exact h
  have hder : -1 / R + (n₁ / n₂) * (1 / s - -1 / R) = -((n₂ - n₁) / R - n₁ / s) / n₂ := by
    field_simp [hR, hs, hn₂]
    ring
  have h := (hasDerivAt_nu hR).fun_add harc
  rw [hder] at h
  exact h

/-- Slope limit of the outgoing Snell branch on the axis. -/
private theorem tendsto_beta0_slope {n₁ n₂ R s : ℝ} (hR : R ≠ 0) (hs : s ≠ 0) (hn₂ : n₂ ≠ 0) :
    Tendsto (fun h => sphericalRefractionAngle n₁ n₂ R s 0 h / h) (𝓝[≠] (0 : ℝ))
      (𝓝 (-((n₂ - n₁) / R - n₁ / s) / n₂)) :=
  tendsto_slope_zero_of_hasDerivAt (hasDerivAt_beta0 hR hs hn₂) beta_zero

/-- The outgoing Snell branch tends to `0` at the vertex. -/
private theorem tendsto_beta0_zero {n₁ n₂ R s : ℝ} (hR : R ≠ 0) (hs : s ≠ 0) (hn₂ : n₂ ≠ 0) :
    Tendsto (fun h => sphericalRefractionAngle n₁ n₂ R s 0 h) (𝓝 (0 : ℝ)) (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_zero (hasDerivAt_beta0 hR hs hn₂) beta_zero

/-- Derivative of the sine of the negated normal angle. -/
private theorem hasDerivAt_sin_neg_nu {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun h : ℝ => sin (-sphericalSurfaceNormalAngle R h)) (1 / R) 0 := by
  have hw : HasDerivAt (fun h : ℝ => -sphericalSurfaceNormalAngle R h) (1 / R) 0 := by
    have hder : -(-1 / R) = 1 / R := by ring
    have h := (hasDerivAt_nu hR).neg
    rw [hder] at h
    exact h
  have hder : cos (-sphericalSurfaceNormalAngle R 0) * (1 / R) = 1 / R := by
    rw [neg_nu_zero, Real.cos_zero, one_mul]
  have h := hw.sin
  beta_reduce at h
  rw [hder] at h
  exact h

/-- Derivative of the parallel-ray Snell branch at the vertex. -/
private theorem hasDerivAt_betaP {n₁ n₂ R : ℝ} (hR : R ≠ 0) (hn₂ : n₂ ≠ 0) :
    HasDerivAt (fun h => sphericalSurfaceNormalAngle R h +
        arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h)))
      ((n₁ - n₂) / (n₂ * R)) 0 := by
  have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hmul : HasDerivAt (fun h : ℝ => (n₁ / n₂) * sin (-sphericalSurfaceNormalAngle R h))
      ((n₁ / n₂) * (1 / R)) 0 :=
    (hasDerivAt_sin_neg_nu hR).const_mul (n₁ / n₂)
  have h0 : (n₁ / n₂) * sin (-sphericalSurfaceNormalAngle R 0) ≠ -1 := by
    rw [betaP_arg_zero]; norm_num
  have h1 : (n₁ / n₂) * sin (-sphericalSurfaceNormalAngle R 0) ≠ 1 := by
    rw [betaP_arg_zero]; norm_num
  have harc : HasDerivAt (fun h : ℝ => arcsin ((n₁ / n₂) * sin (-sphericalSurfaceNormalAngle R h)))
      ((n₁ / n₂) * (1 / R)) 0 := by
    have hder : 1 / sqrt (1 - ((n₁ / n₂) * sin (-sphericalSurfaceNormalAngle R 0)) ^ 2) *
        ((n₁ / n₂) * (1 / R)) = (n₁ / n₂) * (1 / R) := by
      rw [betaP_arg_zero, h00]
      simp [Real.sqrt_one]
    have h := (Real.hasDerivAt_arcsin h0 h1).comp 0 hmul
    rw [hder] at h
    exact h
  have hne : n₂ * R ≠ 0 := mul_ne_zero hn₂ hR
  have hder : -1 / R + (n₁ / n₂) * (1 / R) = (n₁ - n₂) / (n₂ * R) := by
    field_simp [hR, hn₂, hne]
    ring
  have h := (hasDerivAt_nu hR).fun_add harc
  rw [hder] at h
  exact h

/-- Slope limit of the parallel-ray Snell branch. -/
private theorem tendsto_betaP_slope {n₁ n₂ R : ℝ} (hR : R ≠ 0) (hn₂ : n₂ ≠ 0) :
    Tendsto (fun h => (sphericalSurfaceNormalAngle R h +
        arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))) / h) (𝓝[≠] (0 : ℝ))
      (𝓝 ((n₁ - n₂) / (n₂ * R))) :=
  tendsto_slope_zero_of_hasDerivAt (hasDerivAt_betaP hR hn₂) betaP_zero

/-- The parallel-ray Snell branch tends to `0` at the vertex. -/
private theorem tendsto_betaP_zero {n₁ n₂ R : ℝ} (hR : R ≠ 0) (hn₂ : n₂ ≠ 0) :
    Tendsto (fun h => sphericalSurfaceNormalAngle R h +
        arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))) (𝓝 (0 : ℝ)) (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_zero (hasDerivAt_betaP hR hn₂) betaP_zero

/-- Derivative of a linear perturbation chain. -/
private theorem hasDerivAt_linear {c : ℝ} :
    HasDerivAt (fun t : ℝ => c * t) c 0 := by
  simpa using (hasDerivAt_id' 0).const_mul c

/-- The surface branch along an aperture perturbation is flat at `0`. -/
private theorem hasDerivAt_X_chain {R b : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun t : ℝ => sphericalSurfaceAbscissa R (b * t)) 0 0 := by
  have hX0 : HasDerivAt (sphericalSurfaceAbscissa R) 0 (b * 0) := by
    simpa using hasDerivAt_X hR
  have hder : (0 : ℝ) * b = 0 := zero_mul b
  have h := hX0.comp 0 hasDerivAt_linear
  rw [hder] at h
  exact h

/-- The normal angle along an aperture perturbation. -/
private theorem hasDerivAt_nu_chain {R b : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun t : ℝ => sphericalSurfaceNormalAngle R (b * t)) ((-1 / R) * b) 0 := by
  have hnu0 : HasDerivAt (sphericalSurfaceNormalAngle R) (-1 / R) (b * 0) := by
    simpa using hasDerivAt_nu hR
  exact hnu0.comp 0 hasDerivAt_linear

/-- Derivative of the off-axis incidence chain at `t = 0`. -/
private theorem hasDerivAt_alpha_chain {R s a b : ℝ} (hR : R ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun t => arctan (((b * t) - (a * t)) / (s + sphericalSurfaceAbscissa R (b * t))))
      ((b - a) / s) 0 := by
  have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hn : HasDerivAt (fun t : ℝ => (b * t) - (a * t)) (b - a) 0 :=
    (hasDerivAt_linear (c := b)).fun_sub (hasDerivAt_linear (c := a))
  have hn0 : (b * 0) - (a * 0) = 0 := by simp
  have hd : HasDerivAt (fun t : ℝ => s + sphericalSurfaceAbscissa R (b * t)) 0 0 := by
    simpa using (hasDerivAt_const 0 s).fun_add (hasDerivAt_X_chain hR)
  have hd0 : s + sphericalSurfaceAbscissa R (b * 0) = s := by simp [X_zero]
  have hd0' : s + sphericalSurfaceAbscissa R (b * 0) ≠ 0 := by rw [hd0]; exact hs
  have hder : ((b - a) * (s + sphericalSurfaceAbscissa R (b * 0)) - ((b * 0) - (a * 0)) * 0) /
      (s + sphericalSurfaceAbscissa R (b * 0)) ^ 2 = (b - a) / s := by
    rw [hn0, hd0]
    field_simp [hs]
    ring
  have hq : HasDerivAt (fun t : ℝ => ((b * t) - (a * t)) / (s + sphericalSurfaceAbscissa R (b * t)))
      ((b - a) / s) 0 := by
    have h := hn.div hd hd0'
    beta_reduce at h
    rw [hder] at h
    exact h
  have hq0 : ((b * 0) - (a * 0)) / (s + sphericalSurfaceAbscissa R (b * 0)) = 0 := by
    rw [hn0, hd0]
    exact zero_div s
  have hder2 : 1 / (1 + (((b * 0) - (a * 0)) / (s + sphericalSurfaceAbscissa R (b * 0))) ^ 2) *
      ((b - a) / s) = (b - a) / s := by
    rw [hq0, h00]
    simp
  have h := hq.arctan
  beta_reduce at h
  rw [hder2] at h
  exact h

/-- The off-axis incidence chain minus the normal chain vanishes at `0`. -/
private theorem uc_zero {R s a b : ℝ} :
    arctan (((b * 0) - (a * 0)) / (s + sphericalSurfaceAbscissa R (b * 0))) -
      sphericalSurfaceNormalAngle R (b * 0) = 0 := by
  rw [mul_zero b, mul_zero a, alpha_inner_zero, nu_zero, sub_zero]

/-- Derivative of the outgoing ray chain for off-axis objects. -/
private theorem hasDerivAt_beta_chain {n₁ n₂ R s a b : ℝ} (hR : R ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun t => sphericalRefractionAngle n₁ n₂ R s (a * t) (b * t))
      ((-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) 0 := by
  have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have huc : HasDerivAt (fun t : ℝ => arctan (((b * t) - (a * t)) /
      (s + sphericalSurfaceAbscissa R (b * t))) - sphericalSurfaceNormalAngle R (b * t))
      ((b - a) / s - (-1 / R) * b) 0 :=
    (hasDerivAt_alpha_chain hR hs).fun_sub (hasDerivAt_nu_chain hR)
  have hsin : HasDerivAt (fun t : ℝ => sin (arctan (((b * t) - (a * t)) /
      (s + sphericalSurfaceAbscissa R (b * t))) - sphericalSurfaceNormalAngle R (b * t)))
      ((b - a) / s - (-1 / R) * b) 0 := by
    have hder : cos (arctan (((b * 0) - (a * 0)) / (s + sphericalSurfaceAbscissa R (b * 0))) -
        sphericalSurfaceNormalAngle R (b * 0)) * ((b - a) / s - (-1 / R) * b) =
        (b - a) / s - (-1 / R) * b := by
      rw [uc_zero, Real.cos_zero, one_mul]
    have h := huc.sin
    beta_reduce at h
    rw [hder] at h
    exact h
  have hmul : HasDerivAt (fun t : ℝ => (n₁ / n₂) * sin (arctan (((b * t) - (a * t)) /
      (s + sphericalSurfaceAbscissa R (b * t))) - sphericalSurfaceNormalAngle R (b * t)))
      ((n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) 0 :=
    hsin.const_mul (n₁ / n₂)
  have harg0 : (n₁ / n₂) * sin (arctan (((b * 0) - (a * 0)) /
      (s + sphericalSurfaceAbscissa R (b * 0))) - sphericalSurfaceNormalAngle R (b * 0)) = 0 := by
    rw [uc_zero, Real.sin_zero, mul_zero]
  have h0 : (n₁ / n₂) * sin (arctan (((b * 0) - (a * 0)) /
      (s + sphericalSurfaceAbscissa R (b * 0))) - sphericalSurfaceNormalAngle R (b * 0)) ≠ -1 := by
    rw [harg0]; norm_num
  have h1 : (n₁ / n₂) * sin (arctan (((b * 0) - (a * 0)) /
      (s + sphericalSurfaceAbscissa R (b * 0))) - sphericalSurfaceNormalAngle R (b * 0)) ≠ 1 := by
    rw [harg0]; norm_num
  have harc : HasDerivAt (fun t : ℝ => arcsin ((n₁ / n₂) * sin (arctan (((b * t) - (a * t)) /
      (s + sphericalSurfaceAbscissa R (b * t))) - sphericalSurfaceNormalAngle R (b * t))))
      ((n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) 0 := by
    have hder : 1 / sqrt (1 - ((n₁ / n₂) * sin (arctan (((b * 0) - (a * 0)) /
        (s + sphericalSurfaceAbscissa R (b * 0))) - sphericalSurfaceNormalAngle R (b * 0))) ^ 2) *
        ((n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) =
        (n₁ / n₂) * ((b - a) / s - (-1 / R) * b) := by
      rw [harg0, h00]
      simp [Real.sqrt_one]
    have h := (Real.hasDerivAt_arcsin h0 h1).comp 0 hmul
    rw [hder] at h
    exact h
  exact (hasDerivAt_nu_chain hR).fun_add harc

/-- The outgoing ray chain vanishes at `0`. -/
private theorem beta_chain_zero {n₁ n₂ R s a b : ℝ} :
    sphericalRefractionAngle n₁ n₂ R s (a * 0) (b * 0) = 0 := by
  rw [mul_zero a, mul_zero b]
  exact beta_zero

/-- Transverse magnification: the image-plane height has derivative `m * a`. -/
private theorem hasDerivAt_magnification {n₁ n₂ R s a b : ℝ} (hR : R ≠ 0) (hs : s ≠ 0)
    (hn₂ : n₂ ≠ 0) (hP : (n₂ - n₁) / R - n₁ / s ≠ 0) :
    HasDerivAt (fun t => (b * t) + (n₂ / ((n₂ - n₁) / R - n₁ / s) -
        sphericalSurfaceAbscissa R (b * t)) *
        tan (sphericalRefractionAngle n₁ n₂ R s (a * t) (b * t)))
      ((-(n₁ * (n₂ / ((n₂ - n₁) / R - n₁ / s))) / (n₂ * s)) * a) 0 := by
  have hsc : HasDerivAt (fun t : ℝ => n₂ / ((n₂ - n₁) / R - n₁ / s) -
      sphericalSurfaceAbscissa R (b * t)) 0 0 := by
    have hder : -(0 : ℝ) = 0 := neg_zero
    have h : HasDerivAt (fun t : ℝ => n₂ / ((n₂ - n₁) / R - n₁ / s) -
        sphericalSurfaceAbscissa R (b * t)) (-0) 0 :=
      (hasDerivAt_X_chain hR).const_sub (n₂ / ((n₂ - n₁) / R - n₁ / s))
    rw [hder] at h
    exact h
  have hcos : cos (sphericalRefractionAngle n₁ n₂ R s (a * 0) (b * 0)) ≠ 0 := by
    rw [beta_chain_zero, Real.cos_zero]; norm_num
  have htan : HasDerivAt (fun t : ℝ => tan (sphericalRefractionAngle n₁ n₂ R s (a * t) (b * t)))
      ((-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) 0 := by
    have hder : (1 / (cos (sphericalRefractionAngle n₁ n₂ R s (a * 0) (b * 0))) ^ 2) *
        ((-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) =
        (-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b) := by
      rw [beta_chain_zero, Real.cos_zero, one_pow, div_one, one_mul]
    have h := (Real.hasDerivAt_tan hcos).comp 0 (hasDerivAt_beta_chain hR hs)
    rw [hder] at h
    exact h
  have hXb0 : sphericalSurfaceAbscissa R (b * 0) = 0 := by rw [mul_zero b]; exact X_zero
  have hmul2 : HasDerivAt (fun t : ℝ => (n₂ / ((n₂ - n₁) / R - n₁ / s) -
      sphericalSurfaceAbscissa R (b * t)) *
      tan (sphericalRefractionAngle n₁ n₂ R s (a * t) (b * t)))
      ((n₂ / ((n₂ - n₁) / R - n₁ / s)) *
        ((-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b))) 0 := by
    have hder : (0 : ℝ) * tan (sphericalRefractionAngle n₁ n₂ R s (a * 0) (b * 0)) +
        (n₂ / ((n₂ - n₁) / R - n₁ / s) - sphericalSurfaceAbscissa R (b * 0)) *
        ((-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) =
        (n₂ / ((n₂ - n₁) / R - n₁ / s)) *
        ((-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) := by
      rw [beta_chain_zero, hXb0, Real.tan_zero, mul_zero, sub_zero, zero_add]
    have h := hsc.fun_mul htan
    beta_reduce at h
    rw [hder] at h
    exact h
  have htot : HasDerivAt (fun t : ℝ => (b * t) + (n₂ / ((n₂ - n₁) / R - n₁ / s) -
      sphericalSurfaceAbscissa R (b * t)) *
      tan (sphericalRefractionAngle n₁ n₂ R s (a * t) (b * t)))
      (b + (n₂ / ((n₂ - n₁) / R - n₁ / s)) *
        ((-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b))) 0 :=
    hasDerivAt_linear.fun_add hmul2
  have hns : n₂ * s ≠ 0 := mul_ne_zero hn₂ hs
  have hDβ : (-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b) =
      -(b * ((n₂ - n₁) / R - n₁ / s)) / n₂ - n₁ * a / (n₂ * s) := by
    field_simp [hR, hs, hn₂, hns]
    ring
  have hs0P : (n₂ / ((n₂ - n₁) / R - n₁ / s)) * ((n₂ - n₁) / R - n₁ / s) = n₂ :=
    div_mul_cancel₀ _ hP
  have eQ : (n₂ / ((n₂ - n₁) / R - n₁ / s)) * (-(b * ((n₂ - n₁) / R - n₁ / s)) / n₂) = -b := by
    have e : (n₂ / ((n₂ - n₁) / R - n₁ / s)) * (-(b * ((n₂ - n₁) / R - n₁ / s)) / n₂) =
        -(((n₂ / ((n₂ - n₁) / R - n₁ / s)) * ((n₂ - n₁) / R - n₁ / s)) * b / n₂) := by
      ring
    rw [e, hs0P]
    congr 1
    field_simp [hn₂]
  have hder : b + (n₂ / ((n₂ - n₁) / R - n₁ / s)) *
      ((-1 / R) * b + (n₁ / n₂) * ((b - a) / s - (-1 / R) * b)) =
      (-(n₁ * (n₂ / ((n₂ - n₁) / R - n₁ / s))) / (n₂ * s)) * a := by
    rw [hDβ, mul_sub, eQ]
    ring
  rw [hder] at htot
  exact htot

/-! ## B. Admissibility: the sphere identity and persistent bounds -/

/-- The surface branch stays inside the aperture near the vertex. -/
private theorem eball {R : ℝ} (hR : R ≠ 0) : ∀ᶠ h : ℝ in 𝓝 0, |h| < |R| := by
  have hRpos : (0 : ℝ) < |R| := abs_pos.mpr hR
  have hmem := Ioo_mem_nhds (neg_lt_zero.mpr hRpos) hRpos
  exact eventually_of_mem hmem fun h hh => abs_lt.mpr (Set.mem_Ioo.mp hh)

/-- The surface branch lies on the sphere inside the aperture. -/
private theorem sphere_identity {R h : ℝ} (hR : R ≠ 0) (hh : |h| < |R|) :
    (sphericalSurfaceAbscissa R h - R) ^ 2 + h ^ 2 = R ^ 2 := by
  have hRpos : (0 : ℝ) < |R| := abs_pos.mpr hR
  have hnn : (0 : ℝ) ≤ 1 - (h / R) ^ 2 := by
    have h1 : (h / R) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_div]
      exact (div_lt_one hRpos).mpr hh
    linarith
  have hsq : (Real.sqrt (1 - (h / R) ^ 2)) ^ 2 = 1 - (h / R) ^ 2 := Real.sq_sqrt hnn
  have hR2 : (R : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have key : (R * Real.sqrt (1 - (h / R) ^ 2)) ^ 2 = R ^ 2 - h ^ 2 := by
    rw [mul_pow, hsq, div_pow, mul_sub, mul_one, mul_comm (R ^ 2) (h ^ 2 / R ^ 2),
      div_mul_cancel₀ _ hR2]
  have hX : sphericalSurfaceAbscissa R h - R = -(R * Real.sqrt (1 - (h / R) ^ 2)) := by
    unfold sphericalSurfaceAbscissa
    ring
  rw [hX]
  linear_combination key

/-- Strict absolute bounds persist at continuity points. -/
private theorem eventually_abs_lt_of_continuousAt {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f 0)
    (hc : |f 0| < c) : ∀ᶠ h : ℝ in 𝓝 0, |f h| < c := by
  have hmem : Set.Ioo (-c) c ∈ 𝓝 (f 0) := Ioo_mem_nhds (abs_lt.mp hc).1 (abs_lt.mp hc).2
  have e : ∀ᶠ y : ℝ in 𝓝 (f 0), |y| < c :=
    eventually_of_mem hmem fun y hy => abs_lt.mpr (Set.mem_Ioo.mp hy)
  exact Filter.Tendsto.eventually hf e

/-- Positivity persists at continuity points. -/
private theorem eventually_pos_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hc : 0 < f 0) : ∀ᶠ h : ℝ in 𝓝 0, 0 < f h := by
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (f 0) := Ioi_mem_nhds hc
  have e : ∀ᶠ y : ℝ in 𝓝 (f 0), 0 < y :=
    eventually_of_mem hmem fun y hy => Set.mem_Ioi.mp hy
  exact Filter.Tendsto.eventually hf e

/-- The surface branch is continuous at the vertex. -/
private theorem continuousAt_X (R : ℝ) (hR : R ≠ 0) :
    ContinuousAt (sphericalSurfaceAbscissa R) 0 :=
  (hasDerivAt_X hR).continuousAt

/-- The normal angle is continuous at the vertex. -/
private theorem continuousAt_nu (R : ℝ) (hR : R ≠ 0) :
    ContinuousAt (sphericalSurfaceNormalAngle R) 0 :=
  (hasDerivAt_nu hR).continuousAt

/-- The axis incidence angle is continuous at the vertex. -/
private theorem continuousAt_alpha (R : ℝ) {s : ℝ} (hR : R ≠ 0) (hs : s ≠ 0) :
    ContinuousAt (fun h : ℝ => arctan (h / (s + sphericalSurfaceAbscissa R h))) 0 := by
  have hX := continuousAt_X R hR
  have hden : ContinuousAt (fun h : ℝ => s + sphericalSurfaceAbscissa R h) 0 :=
    continuousAt_const.add hX
  have hne : s + sphericalSurfaceAbscissa R 0 ≠ 0 := by
    rw [X_zero, add_zero]
    exact hs
  have hdiv : ContinuousAt (fun h : ℝ => h / (s + sphericalSurfaceAbscissa R h)) 0 :=
    continuousAt_id.div hden hne
  exact Real.continuous_arctan.continuousAt.comp hdiv

/-- The outgoing Snell branch is continuous at the vertex. -/
private theorem continuousAt_beta0 (n₁ n₂ R : ℝ) {s : ℝ} (hR : R ≠ 0) (hs : s ≠ 0) :
    ContinuousAt (fun h : ℝ => sphericalRefractionAngle n₁ n₂ R s 0 h) 0 := by
  have hν := continuousAt_nu R hR
  have hX := continuousAt_X R hR
  have hden : ContinuousAt (fun h : ℝ => s + sphericalSurfaceAbscissa R h) 0 :=
    continuousAt_const.add hX
  have hne : s + sphericalSurfaceAbscissa R 0 ≠ 0 := by
    rw [X_zero, add_zero]
    exact hs
  have hnum : ContinuousAt (fun h : ℝ => h - 0) 0 := continuousAt_id.sub continuousAt_const
  have hdiv : ContinuousAt (fun h : ℝ => (h - 0) / (s + sphericalSurfaceAbscissa R h)) 0 :=
    hnum.div hden hne
  have hα : ContinuousAt (fun h : ℝ => arctan ((h - 0) / (s + sphericalSurfaceAbscissa R h))) 0 :=
    Real.continuous_arctan.continuousAt.comp hdiv
  have hsub : ContinuousAt (fun h : ℝ => arctan ((h - 0) / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h) 0 := hα.sub hν
  have hsin : ContinuousAt (fun h : ℝ => sin (arctan ((h - 0) /
      (s + sphericalSurfaceAbscissa R h)) - sphericalSurfaceNormalAngle R h)) 0 :=
    Real.continuous_sin.continuousAt.comp hsub
  have hmul : ContinuousAt (fun h : ℝ => n₁ / n₂ * sin (arctan ((h - 0) /
      (s + sphericalSurfaceAbscissa R h)) - sphericalSurfaceNormalAngle R h)) 0 :=
    continuousAt_const.mul hsin
  have harc : ContinuousAt (fun h : ℝ => arcsin (n₁ / n₂ * sin (arctan ((h - 0) /
      (s + sphericalSurfaceAbscissa R h)) - sphericalSurfaceNormalAngle R h))) 0 :=
    Real.continuous_arcsin.continuousAt.comp hmul
  have hadd : ContinuousAt (fun h : ℝ => sphericalSurfaceNormalAngle R h + arcsin (n₁ / n₂ *
      sin (arctan ((h - 0) / (s + sphericalSurfaceAbscissa R h)) -
        sphericalSurfaceNormalAngle R h))) 0 := hν.add harc
  exact hadd

/-- The parallel-ray Snell branch is continuous at the vertex. -/
private theorem continuousAt_betaP (n₁ n₂ R : ℝ) (hR : R ≠ 0) :
    ContinuousAt (fun h : ℝ => sphericalSurfaceNormalAngle R h +
      arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))) 0 := by
  have hν := continuousAt_nu R hR
  have hneg : ContinuousAt (fun h : ℝ => -sphericalSurfaceNormalAngle R h) 0 := hν.neg
  have hsin : ContinuousAt (fun h : ℝ => sin (-sphericalSurfaceNormalAngle R h)) 0 :=
    Real.continuous_sin.continuousAt.comp hneg
  have hmul : ContinuousAt (fun h : ℝ => n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h)) 0 :=
    continuousAt_const.mul hsin
  have harc : ContinuousAt (fun h : ℝ =>
      arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))) 0 :=
    Real.continuous_arcsin.continuousAt.comp hmul
  exact hν.add harc

/-- The outgoing branch minus the normal angle is the `arcsin` correction. -/
private theorem beta0_sub {n₁ n₂ R s h : ℝ} :
    sphericalRefractionAngle n₁ n₂ R s 0 h - sphericalSurfaceNormalAngle R h =
      arcsin (n₁ / n₂ * sin (arctan (h / (s + sphericalSurfaceAbscissa R h)) -
        sphericalSurfaceNormalAngle R h)) := by
  simp only [sphericalRefractionAngle, sub_zero, add_sub_cancel_left]

/-- The parallel-ray branch minus the normal angle is the `arcsin` correction. -/
private theorem betaP_sub {n₁ n₂ R h : ℝ} :
    (sphericalSurfaceNormalAngle R h +
      arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))) -
      sphericalSurfaceNormalAngle R h =
      arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h)) :=
  add_sub_cancel_left _ _

/-- Snell's law for the outgoing branch on admissible rays. -/
private theorem snell_beta0 {n₁ n₂ R s h : ℝ} (hn₂ : n₂ ≠ 0)
    (harg : |n₁ / n₂ * sin (arctan (h / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h)| < 1) :
    n₁ * sin (arctan (h / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h) =
      n₂ * sin (sphericalRefractionAngle n₁ n₂ R s 0 h - sphericalSurfaceNormalAngle R h) := by
  have hmem := abs_lt.mp harg
  have e : ∀ t : ℝ, (n₂ : ℝ) * (n₁ / n₂ * t) = n₁ * t := fun t => by
    rw [← mul_assoc, mul_comm n₂ (n₁ / n₂), div_mul_cancel₀ _ hn₂]
  rw [beta0_sub, Real.sin_arcsin (le_of_lt hmem.1) (le_of_lt hmem.2), e]

/-- Snell's law for the parallel-ray branch on admissible rays. -/
private theorem snell_betaP {n₁ n₂ R h : ℝ} (hn₂ : n₂ ≠ 0)
    (harg : |n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h)| < 1) :
    n₁ * sin (-sphericalSurfaceNormalAngle R h) =
      n₂ * sin ((sphericalSurfaceNormalAngle R h +
        arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))) -
        sphericalSurfaceNormalAngle R h) := by
  have hmem := abs_lt.mp harg
  have e : ∀ t : ℝ, (n₂ : ℝ) * (n₁ / n₂ * t) = n₁ * t := fun t => by
    rw [← mul_assoc, mul_comm n₂ (n₁ / n₂), div_mul_cancel₀ _ hn₂]
  rw [betaP_sub, Real.sin_arcsin (le_of_lt hmem.1) (le_of_lt hmem.2), e]

/-- A nonzero slope limit keeps the ray off the axis near the vertex. -/
private theorem eventually_tan_ne {g : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hlim : Tendsto (fun h => g h / h) (𝓝[≠] (0 : ℝ)) (𝓝 L))
    (ebd : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |g h| < π / 2) :
    ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), tan (g h) ≠ 0 := by
  have hgne : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), g h ≠ 0 := by
    have e := hlim.eventually (eventually_ne_nhds hL)
    exact e.mono fun h hne h0 => hne (by rw [h0, zero_div])
  exact (hgne.and ebd).mono fun h hne => tan_ne_zero_of_abs hne.2 hne.1

/-- Bounds near the vertex also hold on a punctured neighbourhood. -/
private theorem eventually_nhdsWithin_of_nhds {p : ℝ → Prop} (e : ∀ᶠ h : ℝ in 𝓝 0, p h) :
    ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), p h :=
  eventually_of_mem (mem_nhdsWithin_of_mem_nhds e) fun _ hh => hh

/-- The paraxial image is finite for nonzero power. -/
private theorem image_ne_zero {n₁ n₂ R s : ℝ} (hn₂ : n₂ ≠ 0)
    (hP : (n₂ - n₁) / R - n₁ / s ≠ 0) : n₂ / ((n₂ - n₁) / R - n₁ / s) ≠ 0 :=
  div_ne_zero hn₂ hP

/-- The imaging equation from the power. -/
private theorem imaging_eq {n₁ n₂ R s : ℝ} (hs : s ≠ 0) (hn₂ : n₂ ≠ 0) :
    n₁ / s + n₂ / (n₂ / ((n₂ - n₁) / R - n₁ / s)) = (n₂ - n₁) / R := by
  field_simp [hs, hn₂]
  ring

/-- A negative image lies on the incoming side exactly for negative power. -/
private theorem image_sign {n₂ P : ℝ} (hn₂ : 0 < n₂) : n₂ / P < 0 ↔ P < 0 := by
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · linarith
  · intro h
    exact Or.inl ⟨hn₂, h⟩

/-- The outgoing focal length from the parallel-ray slope. -/
private theorem focal'_eq {n₁ n₂ R : ℝ} (hR : R ≠ 0) (hn₂ : n₂ ≠ 0) (hn : n₁ ≠ n₂) :
    (0 : ℝ) - ((n₁ - n₂) / (n₂ * R))⁻¹ = n₂ * R / (n₂ - n₁) := by
  have hsub : n₂ - n₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hne : n₂ * R ≠ 0 := mul_ne_zero hn₂ hR
  field_simp [hR, hn₂, hne, hsub]
  ring

/-- The incoming focal object gives zero slope. -/
private theorem slope_f_eq_zero {n₁ n₂ R : ℝ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hR : R ≠ 0)
    (hn : n₁ ≠ n₂) :
    -((n₂ - n₁) / R - n₁ / (n₁ * R / (n₂ - n₁))) / n₂ = 0 := by
  have hsub : n₂ - n₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  field_simp [hn₁, hn₂, hR, hsub]
  ring

/-- The intercept limit is the paraxial image for nonzero power. -/
private theorem intercept_eq_image {n₁ n₂ R s : ℝ} :
    (0 : ℝ) - (-((n₂ - n₁) / R - n₁ / s) / n₂)⁻¹ = n₂ / ((n₂ - n₁) / R - n₁ / s) := by
  have e : (-((n₂ - n₁) / R - n₁ / s) / n₂)⁻¹ = -(n₂ / ((n₂ - n₁) / R - n₁ / s)) := by
    rw [inv_div, div_neg]
  rw [e, sub_neg_eq_add, zero_add]

/-! ## C. Paraxial refraction at a spherical surface -/

section
open Filter Topology Real

/-- For depths `a, b > 0`, refractive indices `n₁, n₂ > 0` and an interior crossing
`0 < x < D`, if the two-leg travel time
`√(a² + t²) / (1 / n₁) + √(b² + (D - t)²) / (1 / n₂)`, with speeds `1 / nᵢ`, is stationary
at `t = x`, then the angles to the normal satisfy `n₁ sin θ₁ = n₂ sin θ₂`, where
`sin θ₁ = x / √(a² + x²)` and `sin θ₂ = (D - x) / √(b² + (D - x)²)`. -/
public theorem refractive_snell_from_stationary {a b D n₁ n₂ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hx : 0 < x) (hxD : x < D)
    (hstat : HasDerivAt (fun t => sqrt (a ^ 2 + t ^ 2) / (1 / n₁) +
      sqrt (b ^ 2 + (D - t) ^ 2) / (1 / n₂)) 0 x) :
    n₁ * (x / sqrt (a ^ 2 + x ^ 2)) =
      n₂ * ((D - x) / sqrt (b ^ 2 + (D - x) ^ 2)) := by
  have h := EarthScience.snell_from_stationary ha hb (one_div_pos.mpr hn₁)
    (one_div_pos.mpr hn₂) hx hxD hstat
  have index_quotient (z n q : ℝ) : z / ((1 / n) * q) = n * (z / q) := by
    rw [one_div_mul_eq_div, div_div_eq_mul_div, mul_comm z n, mul_div_assoc]
  rw [index_quotient, index_quotient] at h
  exact h

end

/-- Paraxial refraction at a spherical surface. Light travels toward `+x`, the vertex is
`(0, 0)`, and the centre is `(R, 0)`, with `R ≠ 0`; thus `R > 0` places the centre on
the outgoing side. The indices are positive and unequal, and the axial object is at `(-s, 0)`
with `s > 0`. The surface branch and principal inverse trigonometric branches select the
physical transmitted ray locally: incidence and transmission angles are measured from the
normal, lie strictly between `-π / 2` and `π / 2`, and exclude total internal reflection.
These local admissibility conditions are conclusions, not additional restrictions on `R` or `s`.
The index form of the stationary-time Snell prerequisite is
`refractive_snell_from_stationary`, which reuses `EarthScience.snell_from_stationary`.

Put `P = (n₂ - n₁) / R - n₁ / s`. If `P ≠ 0`, the signed axis intercept
`s'(h) = X h - h / tan (β 0 h)` tends to `s'₀ = n₂ / P` as `h → 0`, and
`n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R`. The intercept is defined geometrically on a
punctured neighbourhood where its denominator is nonzero. A negative `s'₀` is a virtual
image on the incoming side, obtained by extending outgoing rays backward. If `P = 0`,
`β 0 h / h → 0`: the outgoing ray is parallel to the axis to first paraxial order.

For an object at `(-s, y)`, its ray has height
`Y y h = h + (s'₀ - X h) * tan (β y h)` in the paraxial image plane.
For every transverse perturbation `y = a t` and aperture perturbation `h = b t`, its
derivative at `t = 0` is `m a`, independent of `b`, with
`m = -n₁ s'₀ / (n₂ s)`. This specifies transverse magnification rather than an axial ratio.

Parallel incident rays focus at the signed outgoing focal distance
`f' = n₂ R / (n₂ - n₁)`. The signed incoming focal distance is
`f = n₁ R / (n₂ - n₁)`; an object at `(-f, 0)` gives outgoing rays parallel to first
order. When `f < 0`, this is a virtual object represented by incident rays converging
toward `(-f, 0)`, still traveling toward `+x`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition, Basic Books, 2010, §§26-2, 26-3 and 27-2,
https://www.feynmanlectures.caltech.edu/I_26.html and
https://www.feynmanlectures.caltech.edu/I_27.html;
University of Alberta, PHYS 130 (Fall 2010), Lecture 29, “Images by refraction on
spherical surfaces”,
https://sites.ualberta.ca/~pogosyan/teaching/PHYS_130/FALL_2010/lectures/lect29/lecture29.html. -/
public theorem paraxial_refraction_at_spherical_surface {n₁ n₂ R s : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ ≠ n₂) (hR : R ≠ 0) (hs : 0 < s) :
    let X := sphericalSurfaceAbscissa R
    let ν := sphericalSurfaceNormalAngle R
    let α : ℝ → ℝ := fun h => arctan (h / (s + X h))
    let β := sphericalRefractionAngle n₁ n₂ R s
    let P := (n₂ - n₁) / R - n₁ / s
    let s'₀ := n₂ / P
    let m := -(n₁ * s'₀) / (n₂ * s)
    let Y : ℝ → ℝ → ℝ := fun y h => h + (s'₀ - X h) * tan (β y h)
    let f' := n₂ * R / (n₂ - n₁)
    let f := n₁ * R / (n₂ - n₁)
    let βParallel : ℝ → ℝ := fun h => ν h + arcsin (n₁ / n₂ * sin (-ν h))
    X 0 = 0 ∧
    (∀ᶠ h in 𝓝 (0 : ℝ),
      |h| < |R| ∧ (X h - R) ^ 2 + h ^ 2 = R ^ 2 ∧ 0 < s + X h ∧
      |α h - ν h| < π / 2 ∧ |n₁ / n₂ * sin (α h - ν h)| < 1 ∧
      |β 0 h - ν h| < π / 2 ∧ |β 0 h| < π / 2 ∧
      n₁ * sin (α h - ν h) = n₂ * sin (β 0 h - ν h)) ∧
    Tendsto (fun h => β 0 h / h) (𝓝[≠] (0 : ℝ)) (𝓝 (-P / n₂)) ∧
    (P ≠ 0 → (
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), tan (β 0 h) ≠ 0 ∧
        h + (X h - h / tan (β 0 h) - X h) * tan (β 0 h) = 0) ∧
      Tendsto (fun h => X h - h / tan (β 0 h)) (𝓝[≠] (0 : ℝ)) (𝓝 s'₀) ∧
      s'₀ ≠ 0 ∧ n₁ / s + n₂ / s'₀ = (n₂ - n₁) / R ∧
      (s'₀ < 0 ↔ P < 0) ∧
      (∀ a b : ℝ, HasDerivAt (fun t => Y (a * t) (b * t)) (m * a) 0))) ∧
    (P = 0 → Tendsto (fun h => β 0 h / h) (𝓝[≠] (0 : ℝ)) (𝓝 0)) ∧
    (f' ≠ 0 ∧
      (∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < |R| ∧
        |n₁ / n₂ * sin (-ν h)| < 1 ∧ |βParallel h| < π / 2 ∧ tan (βParallel h) ≠ 0 ∧
        n₁ * sin (-ν h) = n₂ * sin (βParallel h - ν h)) ∧
      Tendsto (fun h => X h - h / tan (βParallel h)) (𝓝[≠] (0 : ℝ)) (𝓝 f')) ∧
    (f ≠ 0 ∧ Tendsto (fun h => sphericalRefractionAngle n₁ n₂ R f 0 h / h)
      (𝓝[≠] (0 : ℝ)) (𝓝 0)) := by
  have hs0 : s ≠ 0 := hs.ne'
  have hn₂0 : n₂ ≠ 0 := hn₂.ne'
  have hn₁0 : n₁ ≠ 0 := hn₁.ne'
  have hsub : n₂ - n₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hpi : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hX := continuousAt_X R hR
  have hν := continuousAt_nu R hR
  have hα := continuousAt_alpha R hR hs0
  have hβ0 := continuousAt_beta0 n₁ n₂ R hR hs0
  have hβP := continuousAt_betaP n₁ n₂ R hR
  have eball0 : ∀ᶠ h : ℝ in 𝓝 0, |h| < |R| := eball hR
  have epos : ∀ᶠ h : ℝ in 𝓝 0, 0 < s + sphericalSurfaceAbscissa R h :=
    eventually_pos_of_continuousAt (continuousAt_const.add hX) (by simpa [X_zero] using hs)
  have han : ContinuousAt (fun h : ℝ => arctan (h / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h) 0 := hα.sub hν
  have eαν : ∀ᶠ h : ℝ in 𝓝 0, |arctan (h / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h| < π / 2 :=
    eventually_abs_lt_of_continuousAt han (by simpa [alpha_zero, nu_zero] using hpi)
  have hsinαν : ContinuousAt (fun h : ℝ => sin (arctan (h / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h)) 0 :=
    Real.continuous_sin.continuousAt.comp han
  have hargαν : ContinuousAt (fun h : ℝ => n₁ / n₂ * sin (arctan (h /
      (s + sphericalSurfaceAbscissa R h)) - sphericalSurfaceNormalAngle R h)) 0 :=
    continuousAt_const.mul hsinαν
  have earg : ∀ᶠ h : ℝ in 𝓝 0, |n₁ / n₂ * sin (arctan (h / (s + sphericalSurfaceAbscissa R h)) -
      sphericalSurfaceNormalAngle R h)| < 1 :=
    eventually_abs_lt_of_continuousAt hargαν (by simp [nu_zero])
  have hβν : ContinuousAt (fun h : ℝ => sphericalRefractionAngle n₁ n₂ R s 0 h -
      sphericalSurfaceNormalAngle R h) 0 := hβ0.sub hν
  have eβν : ∀ᶠ h : ℝ in 𝓝 0, |sphericalRefractionAngle n₁ n₂ R s 0 h -
      sphericalSurfaceNormalAngle R h| < π / 2 :=
    eventually_abs_lt_of_continuousAt hβν (by simpa [beta_zero, nu_zero] using hpi)
  have eβ : ∀ᶠ h : ℝ in 𝓝 0, |sphericalRefractionAngle n₁ n₂ R s 0 h| < π / 2 :=
    eventually_abs_lt_of_continuousAt hβ0 (by simpa [beta_zero] using hpi)
  have hnegP : ContinuousAt (fun h : ℝ => -sphericalSurfaceNormalAngle R h) 0 := hν.neg
  have hsinP : ContinuousAt (fun h : ℝ => sin (-sphericalSurfaceNormalAngle R h)) 0 :=
    Real.continuous_sin.continuousAt.comp hnegP
  have hargP : ContinuousAt (fun h : ℝ => n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h)) 0 :=
    continuousAt_const.mul hsinP
  have eargP : ∀ᶠ h : ℝ in 𝓝 0, |n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h)| < 1 :=
    eventually_abs_lt_of_continuousAt hargP (by simp [nu_zero])
  have eβP : ∀ᶠ h : ℝ in 𝓝 0, |sphericalSurfaceNormalAngle R h +
      arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))| < π / 2 :=
    eventually_abs_lt_of_continuousAt hβP (by simp only [betaP_zero, abs_zero]; exact hpi)
  have hslope : Tendsto (fun h => sphericalRefractionAngle n₁ n₂ R s 0 h / h) (𝓝[≠] (0 : ℝ))
      (𝓝 (-((n₂ - n₁) / R - n₁ / s) / n₂)) :=
    tendsto_beta0_slope hR hs0 hn₂0
  have hslopeP : Tendsto (fun h => (sphericalSurfaceNormalAngle R h +
      arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))) / h) (𝓝[≠] (0 : ℝ))
      (𝓝 ((n₁ - n₂) / (n₂ * R))) :=
    tendsto_betaP_slope hR hn₂0
  have hXlim : Tendsto (sphericalSurfaceAbscissa R) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    (tendsto_X hR).mono_left nhdsWithin_le_nhds
  refine ⟨X_zero, ?_, hslope, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eball0, epos, eαν, earg, eβν, eβ] with h hball hpos han' harg hbn hb
    refine ⟨hball, sphere_identity hR hball, hpos, han', harg, hbn, hb, ?_⟩
    exact snell_beta0 hn₂0 harg
  · intro hP
    have hL : -((n₂ - n₁) / R - n₁ / s) / n₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hP) hn₂0
    have hlim := tendsto_intercept hXlim (tendsto_beta0_zero hR hs0 hn₂0) hslope hL
    rw [intercept_eq_image] at hlim
    have ebd : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |sphericalRefractionAngle n₁ n₂ R s 0 h| < π / 2 :=
      eventually_nhdsWithin_of_nhds eβ
    have etan : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), tan (sphericalRefractionAngle n₁ n₂ R s 0 h) ≠ 0 :=
      eventually_tan_ne hL hslope ebd
    refine ⟨?_, hlim, image_ne_zero hn₂0 hP, imaging_eq hs0 hn₂0, image_sign hn₂, ?_⟩
    · filter_upwards [etan] with h ht
      exact ⟨ht, intercept_mem ht⟩
    · intro a b
      exact hasDerivAt_magnification hR hs0 hn₂0 hP
  · intro hP0
    have hP0' : (n₂ - n₁) / R - n₁ / s = 0 := hP0
    have hslope0 := hslope
    rw [hP0', neg_zero, zero_div] at hslope0
    exact hslope0
  · have hLP : (n₁ - n₂) / (n₂ * R) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero hn₂0 hR)
    have hlimP := tendsto_intercept hXlim (tendsto_betaP_zero hR hn₂0) hslopeP hLP
    rw [focal'_eq hR hn₂0 hn] at hlimP
    have eballP : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |h| < |R| := eventually_nhdsWithin_of_nhds eball0
    have eargP' : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
        |n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h)| < 1 :=
      eventually_nhdsWithin_of_nhds eargP
    have eβP' : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |sphericalSurfaceNormalAngle R h +
        arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))| < π / 2 :=
      eventually_nhdsWithin_of_nhds eβP
    have etanP : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), tan (sphericalSurfaceNormalAngle R h +
        arcsin (n₁ / n₂ * sin (-sphericalSurfaceNormalAngle R h))) ≠ 0 :=
      eventually_tan_ne hLP hslopeP eβP'
    refine ⟨div_ne_zero (mul_ne_zero hn₂0 hR) hsub, ?_, hlimP⟩
    filter_upwards [eballP, eargP', eβP', etanP] with h hball hargP hbP htanP
    refine ⟨hball, hargP, hbP, htanP, ?_⟩
    exact snell_betaP hn₂0 hargP
  · have hf : n₁ * R / (n₂ - n₁) ≠ 0 := div_ne_zero (mul_ne_zero hn₁0 hR) hsub
    have hslopeF : Tendsto (fun h => sphericalRefractionAngle n₁ n₂ R (n₁ * R / (n₂ - n₁)) 0 h / h)
        (𝓝[≠] (0 : ℝ)) (𝓝 (-((n₂ - n₁) / R - n₁ / (n₁ * R / (n₂ - n₁))) / n₂)) :=
      tendsto_beta0_slope hR hf hn₂0
    rw [slope_f_eq_zero hn₁0 hn₂0 hR hn] at hslopeF
    refine ⟨hf, hslopeF⟩

end WantedExt.Physics
