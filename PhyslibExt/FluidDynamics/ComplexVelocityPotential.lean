/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Topology.LocallyConstant.Basic
import MathlibExt.Analysis.Complex.PrimitiveSimplyConnected

/-!
# Complex velocity potential of a planar irrotational incompressible flow

A steady planar incompressible irrotational flow has a holomorphic complex velocity, locally the
derivative of a complex potential whose real and imaginary parts are the velocity potential and
the stream function.

## i. Overview

Identify the plane with `ℂ`, and let `(u, v)` be a `C¹` velocity field on an open set `D ⊆ ℂ`
that is incompressible (`∂u/∂x + ∂v/∂y = 0`) and irrotational (`∂v/∂x - ∂u/∂y = 0`), with
spatial derivatives the real derivatives in the directions `1` and `I`. These are the
Cauchy–Riemann equations for the complex velocity `W = u - I v`, so `W` is holomorphic.

A primitive `w` of `W`, the complex potential, exists on every disc in `D`
(`DifferentiableOn.isExactOn_ball`) and on `D` itself when `D` is simply connected
(`DifferentiableOn.isExactOn_of_isSimplyConnected`). Two primitives on a connected open set
differ by a constant. The real part `φ` of a primitive is a velocity potential and its imaginary
part `ψ` a stream function: both are harmonic, `∇φ = (u, v)` and `∇ψ = (-v, u)`. Where `W ≠ 0`,
the level directions of `φ` and `ψ` are orthogonal, and a `C¹` curve along which `ψ` is constant
is tangent to the velocity.

Along a `C¹` loop `γ` on `[0, 1]`, a continuation of the potential is a function of the parameter
that agrees near each parameter value with a primitive on a disc. Continuations exist, the
increment of each one is the contour integral `∫ W (γ t) γ' t dt`, and this integral is
`Γ + I Q`, with `Γ` the circulation and `Q` the flux across the loop. A nonzero period rules out a
primitive on all of `D`.

None of this uses connectedness of `D`: the uniqueness of primitives is proved on each connected
open subdomain, and simple connectivity includes connectedness. So the result is proved for an
open `D` (`FluidDynamics.PlanarPotentialFlow.complex_velocity_potential`), and the source's form,
which also assumes `D` connected, follows from it (`WantedExt.Physics.complex_velocity_potential`).

## ii. Key results

- `FluidDynamics.PlanarPotentialFlow.complex_velocity_potential`: the complex velocity, the
  complex potential, the velocity potential and stream function, and the periods of the potential
  round loops, on an open set.
- `WantedExt.Physics.complex_velocity_potential`: the same, in the source's form, for an open
  connected set.

## iii. Table of contents

- A. The complex velocity
- B. Velocity potential and stream function
- C. Continuation along a loop
- D. The complex velocity potential
- E. The source's form

## iv. References

- [D. Tong, *Fluid Mechanics* (§1.1.4, pp. 10–11; §2.3, p. 32; §2.4, p. 42)][tong2026fluids].
- [H. Lamb, *Hydrodynamics* (Arts. 59, 60 and 62, pp. 62–68)][lamb1932hydrodynamics]. Lamb
  takes the velocity to be `-∇φ` and counts the stream function with the opposite sign, so his
  velocity potential, stream function and complex potential are the negatives of `φ`, `ψ` and
  `w` here.
- [G. K. Batchelor, *An Introduction to Fluid Dynamics*
  (Chapter 6, pp. 378–420)][batchelor1967fluid] (not read; unverified).
- [L. D. Landau and E. M. Lifshitz, *Fluid Mechanics* (§10)][landau1987fluid] (not read;
  unverified). The roadmap page and the source's form cite §10 at pp. 26–30, but the second
  edition's table of contents puts §10 on pp. 17–25 and §11 on pp. 26–30.
-/

open Set Complex Metric Filter Topology MeasureTheory

namespace FluidDynamics.PlanarPotentialFlow

/-!
## A. The complex velocity
-/

/-- The real derivative of `u - I v` is `u' - I v'`. -/
private lemma hasFDerivAt_sub_I_mul {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    HasFDerivAt (fun z => (u z : ℂ) - I * (v z : ℂ))
      (ofRealCLM.comp (fderiv ℝ u z) - I • ofRealCLM.comp (fderiv ℝ v z)) z :=
  (ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt).sub
    ((ofRealCLM.hasFDerivAt.comp z hv.hasFDerivAt).const_mul I)

private lemma fderiv_sub_I_mul_apply {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (a : ℂ) :
    fderiv ℝ (fun z => (u z : ℂ) - I * (v z : ℂ)) z a =
      (fderiv ℝ u z a : ℂ) - I * (fderiv ℝ v z a : ℂ) := by
  rw [(hasFDerivAt_sub_I_mul hu hv).fderiv]
  simp

/-- Incompressibility and irrotationality are the Cauchy–Riemann equations for `u - I v`. -/
private lemma fderiv_sub_I_mul_I {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (hdiv : fderiv ℝ u z 1 + fderiv ℝ v z I = 0)
    (hcurl : fderiv ℝ v z 1 - fderiv ℝ u z I = 0) :
    fderiv ℝ (fun z => (u z : ℂ) - I * (v z : ℂ)) z I =
      I * fderiv ℝ (fun z => (u z : ℂ) - I * (v z : ℂ)) z 1 := by
  rw [fderiv_sub_I_mul_apply hu hv, fderiv_sub_I_mul_apply hu hv,
    show fderiv ℝ u z I = fderiv ℝ v z 1 by linarith,
    show fderiv ℝ v z I = -fderiv ℝ u z 1 by linarith]
  push_cast
  linear_combination (fderiv ℝ v z 1 : ℂ) * I_sq

private lemma differentiableAt_sub_I_mul {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (hdiv : fderiv ℝ u z 1 + fderiv ℝ v z I = 0)
    (hcurl : fderiv ℝ v z 1 - fderiv ℝ u z I = 0) :
    DifferentiableAt ℂ (fun z => (u z : ℂ) - I * (v z : ℂ)) z :=
  differentiableAt_complex_iff_differentiableAt_real.2
    ⟨(hasFDerivAt_sub_I_mul hu hv).differentiableAt, by
      rw [smul_eq_mul]; exact fderiv_sub_I_mul_I hu hv hdiv hcurl⟩

/-!
## B. Velocity potential and stream function
-/

/-- The real derivative of the real part of a function with complex derivative `c`. -/
private lemma fderiv_re_apply {w : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt w c z) :
    DifferentiableAt ℝ (fun x => (w x).re) z ∧
      ∀ a, fderiv ℝ (fun x => (w x).re) z a = (a * c).re := by
  have h' : HasFDerivAt (fun x => (w x).re) _ z :=
    reCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
  exact ⟨h'.differentiableAt, fun a => by rw [h'.fderiv]; simp⟩

/-- The real derivative of the imaginary part of a function with complex derivative `c`. -/
private lemma fderiv_im_apply {w : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt w c z) :
    DifferentiableAt ℝ (fun x => (w x).im) z ∧
      ∀ a, fderiv ℝ (fun x => (w x).im) z a = (a * c).im := by
  have h' : HasFDerivAt (fun x => (w x).im) _ z :=
    imCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
  exact ⟨h'.differentiableAt, fun a => by rw [h'.fderiv]; simp⟩

/-- If `c ≠ 0`, `Re (a c) = 0` and `Im (b c) = 0`, then `a` and `b` are orthogonal. -/
private lemma inner_eq_zero_of_re_mul_of_im_mul {a b c : ℂ} (hc : c ≠ 0) (ha : (a * c).re = 0)
    (hb : (b * c).im = 0) : inner ℝ a b = 0 := by
  have hc' : 0 < c.re ^ 2 + c.im ^ 2 := by
    rw [sq, sq, ← normSq_apply]
    exact normSq_pos.2 hc
  rw [Complex.inner]
  simp only [mul_re, mul_im, conj_re, conj_im] at ha hb ⊢
  have key : (a.re * b.re + a.im * b.im) * (c.re ^ 2 + c.im ^ 2) = 0 := by
    linear_combination (b.re * c.re - b.im * c.im) * ha + (a.re * c.im + a.im * c.re) * hb
  linear_combination (mul_eq_zero.1 key).resolve_right hc'.ne'

/-- If `c ≠ 0` and `g c` is real, then `g` is a real multiple of `conj c`. -/
private lemma exists_smul_conj_of_im_mul {g c : ℂ} (hc : c ≠ 0) (h : (g * c).im = 0) :
    ∃ s : ℝ, g = s • (starRingEnd ℂ) c := by
  refine ⟨(g * c).re / normSq c, ?_⟩
  have hn : (normSq c : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.2 hc).ne'
  have hgc : g * c = ((g * c).re : ℂ) := Complex.ext (ofReal_re _).symm (by rw [h, ofReal_im])
  rw [Complex.real_smul, ofReal_div, ← hgc, div_mul_eq_mul_div, eq_div_iff hn, mul_assoc,
    mul_conj]

/-- If `Im w` is constant along a `C¹` curve `γ` and `w` has complex derivative `c` at `γ t`,
then `γ' t * c` is real. -/
private lemma im_mul_eq_zero_of_im_const {w : ℂ → ℂ} {c : ℂ} {γ : ℝ → ℂ} {a b k t : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ioo a b)) (hk : ∀ s ∈ Ioo a b, (w (γ s)).im = k) (ht : t ∈ Ioo a b)
    (hw : HasDerivAt w c (γ t)) : (deriv γ t * c).im = 0 := by
  have hγt : HasDerivAt γ (deriv γ t) t :=
    ((hγ.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  obtain ⟨hd, hfd⟩ := fderiv_im_apply hw
  have h0 : HasDerivAt (fun s => (w (γ s)).im) 0 t :=
    (hasDerivAt_const t k).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hk s hs)
  rw [← hfd]
  exact (hd.hasFDerivAt.comp_hasDerivAt t hγt).unique h0

/-- The real and imaginary parts of a primitive `w` of `u - I v` on an open set are a velocity
potential and a stream function: harmonic, with gradients `(u, v)` and `(-v, u)`, with orthogonal
level directions where `u - I v ≠ 0`, and with the velocity tangent to each `C¹` curve along which
the stream function is constant. -/
private lemma potential_properties {S : Set ℂ} (hS : IsOpen S) {u v : ℂ → ℝ} {w : ℂ → ℂ}
    (hw : ∀ z ∈ S, HasDerivAt w ((u z : ℂ) - I * (v z : ℂ)) z) :
    DifferentiableOn ℂ w S ∧
    InnerProductSpace.HarmonicOnNhd (fun z => (w z).re) S ∧
    InnerProductSpace.HarmonicOnNhd (fun z => (w z).im) S ∧
    (∀ z ∈ S,
      fderiv ℝ (fun z => (w z).re) z 1 = u z ∧ fderiv ℝ (fun z => (w z).im) z I = u z ∧
      fderiv ℝ (fun z => (w z).re) z I = v z ∧ fderiv ℝ (fun z => (w z).im) z 1 = -v z ∧
      Laplacian.laplacian (fun z => (w z).re) z = 0 ∧
      Laplacian.laplacian (fun z => (w z).im) z = 0) ∧
    (∀ z ∈ S, (u z : ℂ) - I * (v z : ℂ) ≠ 0 → ∀ a b : ℂ,
      fderiv ℝ (fun z => (w z).re) z a = 0 → fderiv ℝ (fun z => (w z).im) z b = 0 →
        inner ℝ a b = 0) ∧
    (∀ (γ : ℝ → ℂ) (a b k : ℝ), ContDiffOn ℝ 1 γ (Ioo a b) →
      (∀ t ∈ Ioo a b, γ t ∈ S) → (∀ t ∈ Ioo a b, (w (γ t)).im = k) →
      ∀ t ∈ Ioo a b, (u (γ t) : ℂ) - I * (v (γ t) : ℂ) ≠ 0 →
        ∃ speed : ℝ, deriv γ t = speed • ((u (γ t) : ℂ) + I * (v (γ t) : ℂ))) := by
  have hwa : ∀ z ∈ S, AnalyticAt ℂ w z := fun z hz =>
    DifferentiableOn.analyticAt (fun y hy => (hw y hy).differentiableAt.differentiableWithinAt)
      (hS.mem_nhds hz)
  have hφ : InnerProductSpace.HarmonicOnNhd (fun z => (w z).re) S := fun z hz =>
    (hwa z hz).harmonicAt_re
  have hψ : InnerProductSpace.HarmonicOnNhd (fun z => (w z).im) S := fun z hz =>
    (hwa z hz).harmonicAt_im
  refine ⟨fun z hz => (hw z hz).differentiableAt.differentiableWithinAt, hφ, hψ,
    fun z hz => ?_, fun z hz hWz a b ha hb => ?_, fun γ a b k hγ hγS hk t ht hWt => ?_⟩
  · have hre := (fderiv_re_apply (hw z hz)).2
    have him := (fderiv_im_apply (hw z hz)).2
    refine ⟨?_, ?_, ?_, ?_, by simpa using (hφ z hz).2.eq_of_nhds,
      by simpa using (hψ z hz).2.eq_of_nhds⟩ <;>
      simp [hre, him]
  · rw [(fderiv_re_apply (hw z hz)).2] at ha
    rw [(fderiv_im_apply (hw z hz)).2] at hb
    exact inner_eq_zero_of_re_mul_of_im_mul hWz ha hb
  · obtain ⟨s, hs⟩ := exists_smul_conj_of_im_mul hWt
      (im_mul_eq_zero_of_im_const hγ hk ht (hw _ (hγS t ht)))
    refine ⟨s, hs.trans (congrArg (s • ·) ?_)⟩
    simp only [map_sub, map_mul, conj_ofReal, conj_I]
    ring

/-!
## C. Continuation along a loop
-/

/-- Near each parameter value, a `C¹` path `γ` on `[0, 1]` stays in a disc contained in `D`. -/
private lemma exists_ball_along {D : Set ℂ} {γ : ℝ → ℂ} (hD : IsOpen D)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ ball (γ t) r ⊆ D ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < ε → γ s ∈ ball (γ t) r := by
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD (γ t) (hγD t ht)
  obtain ⟨ε, hε, hγε⟩ := Metric.continuousWithinAt_iff.mp (hγ t ht) r hr
  exact ⟨r, hr, hrD, ε, hε, fun s hs hst => hγε hs (by rwa [Real.dist_eq])⟩

private lemma intervalIntegrable_mul_derivWithin {W : ℂ → ℂ} {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hWγ : ContinuousOn (fun t => W (γ t)) (Icc 0 1)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun τ => W (γ τ) * derivWithin γ (Icc 0 1) τ) volume s t :=
  ((hWγ.mul (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).mono
    (uIcc_subset_Icc hs ht)).intervalIntegrable

/-- Where `γ` stays in a set on which `w` is a primitive of `W`, the integral of
`W (γ τ) γ' τ` is the increment of `w ∘ γ`. -/
private lemma integral_eq_sub_of_primitive {W w : ℂ → ℂ} {γ : ℝ → ℂ} {B : Set ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hWγ : ContinuousOn (fun t => W (γ t)) (Icc 0 1))
    (hw : ∀ z ∈ B, HasDerivAt w (W z) z) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hB : ∀ τ ∈ uIcc t s, γ τ ∈ B) :
    ∫ τ in t..s, W (γ τ) * derivWithin γ (Icc 0 1) τ = w (γ s) - w (γ t) := by
  have hsub : uIcc t s ⊆ Icc 0 1 := uIcc_subset_Icc ht hs
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun τ => w (γ τ))
    (fun τ hτ => ((hw _ (hB τ hτ)).continuousAt.comp_continuousWithinAt
      (hγ.continuousOn.mono hsub τ hτ))) (fun τ hτ => ?_)
    (intervalIntegrable_mul_derivWithin hγ hWγ ht hs)
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 :=
    ⟨(le_min ht.1 hs.1).trans_lt hτ.1, hτ.2.trans_le (max_le ht.2 hs.2)⟩
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 τ := Icc_mem_nhds hτ'.1 hτ'.2
  have hd : HasDerivAt γ (deriv γ τ) τ :=
    ((hγ.differentiableOn one_ne_zero τ (Ioo_subset_Icc_self hτ')).differentiableAt
      hmem).hasDerivAt
  rw [derivWithin_of_mem_nhds hmem]
  exact ((hw _ (hB τ (Ioo_subset_Icc_self hτ))).comp τ hd).hasDerivWithinAt

/-- A function of the parameter that agrees near each parameter value with a primitive of `W`
along `γ` has increment `∫ W (γ t) γ' t dt` over `[0, 1]`. -/
private lemma sub_eq_integral_of_continuation {W : ℂ → ℂ} {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hWγ : ContinuousOn (fun t => W (γ t)) (Icc 0 1))
    {F : ℝ → ℂ} (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∃ (B : Set ℂ) (w : ℂ → ℂ),
      (∀ z ∈ B, HasDerivAt w (W z) z) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < ε → γ s ∈ B ∧ F s = w (γ s)) :
    F 1 - F 0 = ∫ t in (0 : ℝ)..1, W (γ t) * derivWithin γ (Icc 0 1) t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- `F` minus the integral from `0` is locally constant on `[0, 1]`, hence constant.
  let G : Icc (0 : ℝ) 1 → ℂ := fun s =>
    F s - ∫ τ in (0 : ℝ)..s, W (γ τ) * derivWithin γ (Icc 0 1) τ
  have hG : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t, ht⟩
    obtain ⟨B, w, hw, ε, hε, hloc⟩ := hF t ht
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε, hε, ?_⟩
    rintro ⟨s, hs⟩ hst
    have hst' : |s - t| < ε := by simpa [Subtype.dist_eq, Real.dist_eq] using hst
    have hB : ∀ τ ∈ uIcc t s, γ τ ∈ B := fun τ hτ =>
      (hloc τ (uIcc_subset_Icc ht hs hτ) ((abs_sub_left_of_mem_uIcc hτ).trans_lt hst')).1
    have e1 := (hloc s hs hst').2
    have e2 := (hloc t ht (by simpa using hε)).2
    have i1 := integral_eq_sub_of_primitive hγ hWγ hw hs ht hB
    have i2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_derivWithin hγ hWγ h0 ht)
      (intervalIntegrable_mul_derivWithin hγ hWγ ht hs)
    simp only [G]
    linear_combination e1 - e2 + i2 - i1
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have := hG.apply_eq_of_preconnectedSpace ⟨1, h1⟩ ⟨0, h0⟩
  simp only [G, intervalIntegral.integral_same, sub_zero] at this
  linear_combination this

/-- A continuation along `γ` of the primitives of `W` on discs in `D`, vanishing at `0`. -/
private lemma exists_continuation {D : Set ℂ} {W : ℂ → ℂ} {γ : ℝ → ℂ} (hD : IsOpen D)
    (hW : ∀ (c : ℂ) (r : ℝ), ball c r ⊆ D → IsExactOn W (ball c r))
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D)
    (hWγ : ContinuousOn (fun t => W (γ t)) (Icc 0 1)) :
    ∃ F : ℝ → ℂ, F 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ (r : ℝ) (w : ℂ → ℂ),
      0 < r ∧ ball (γ t) r ⊆ D ∧ (∀ z ∈ ball (γ t) r, HasDerivAt w (W z) z) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) 1,
          |s - t| < ε → γ s ∈ ball (γ t) r ∧ F s = w (γ s) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun s => ∫ τ in (0 : ℝ)..s, W (γ τ) * derivWithin γ (Icc 0 1) τ,
    intervalIntegral.integral_same, fun t ht => ?_⟩
  obtain ⟨r, hr, hrD, ε, hε, hγr⟩ := exists_ball_along hD hγ.continuousOn hγD ht
  obtain ⟨w₀, hw₀⟩ := hW (γ t) r hrD
  refine ⟨r, fun z => w₀ z + ((∫ τ in (0 : ℝ)..t, W (γ τ) * derivWithin γ (Icc 0 1) τ) -
    w₀ (γ t)), hr, hrD, fun z hz => (hw₀ z hz).add_const _, ε, hε,
    fun s hs hst => ⟨hγr s hs hst, ?_⟩⟩
  have hB : ∀ τ ∈ uIcc t s, γ τ ∈ ball (γ t) r := fun τ hτ =>
    hγr τ (uIcc_subset_Icc ht hs hτ) ((abs_sub_left_of_mem_uIcc hτ).trans_lt hst)
  have i1 := integral_eq_sub_of_primitive hγ hWγ hw₀ hs ht hB
  have i2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_derivWithin hγ hWγ h0 ht)
    (intervalIntegrable_mul_derivWithin hγ hWγ ht hs)
  change (∫ τ in (0 : ℝ)..s, W (γ τ) * derivWithin γ (Icc 0 1) τ) =
    w₀ (γ s) + ((∫ τ in (0 : ℝ)..t, W (γ τ) * derivWithin γ (Icc 0 1) τ) - w₀ (γ t))
  linear_combination -i2 + i1

/-- The contour integral of `u - I v` along `γ` is circulation plus `I` times flux. -/
private lemma integral_eq_circulation_add_flux {D : Set ℂ} {u v : ℂ → ℝ}
    (hu : ContinuousOn u D) (hv : ContinuousOn v D) {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) :
    ∫ t in (0 : ℝ)..1, ((u (γ t) : ℂ) - I * (v (γ t) : ℂ)) * derivWithin γ (Icc 0 1) t =
      ((∫ t in (0 : ℝ)..1, u (γ t) * (derivWithin γ (Icc 0 1) t).re +
          v (γ t) * (derivWithin γ (Icc 0 1) t).im : ℝ) : ℂ) +
        I * ((∫ t in (0 : ℝ)..1, u (γ t) * (derivWithin γ (Icc 0 1) t).im -
          v (γ t) * (derivWithin γ (Icc 0 1) t).re : ℝ) : ℂ) := by
  have hγ' := hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have huγ : ContinuousOn (fun t => u (γ t)) (Icc 0 1) := hu.comp hγ.continuousOn hγD
  have hvγ : ContinuousOn (fun t => v (γ t)) (Icc 0 1) := hv.comp hγ.continuousOn hγD
  have hre := continuous_re.comp_continuousOn hγ'
  have him := continuous_im.comp_continuousOn hγ'
  have hΓ : IntervalIntegrable (fun t => ((u (γ t) * (derivWithin γ (Icc 0 1) t).re +
      v (γ t) * (derivWithin γ (Icc 0 1) t).im : ℝ) : ℂ)) volume 0 1 :=
    (continuous_ofReal.comp_continuousOn
      ((huγ.mul hre).add (hvγ.mul him))).intervalIntegrable_of_Icc zero_le_one
  have hQ : IntervalIntegrable (fun t => I * ((u (γ t) * (derivWithin γ (Icc 0 1) t).im -
      v (γ t) * (derivWithin γ (Icc 0 1) t).re : ℝ) : ℂ)) volume 0 1 :=
    (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
      ((huγ.mul him).sub (hvγ.mul hre)))).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hΓ hQ]
  refine intervalIntegral.integral_congr fun t _ => ?_
  apply Complex.ext
  · simp
  · simp
    ring

/-!
## D. The complex velocity potential
-/

/-- A steady `C¹` incompressible irrotational planar velocity on an open set `D` has holomorphic
complex velocity `W = u - i v`. It has a holomorphic primitive on `D` when `D` is simply connected
and on every disk `ball c r` contained in `D`, of any radius (the disk is empty when `r ≤ 0`).
On every open connected set `S`, which need not lie in `D`, two primitives of `W` differ by an
additive complex constant, adding a constant to a primitive gives a primitive, and every
primitive has harmonic real and imaginary parts with the velocity and stream-function derivative
identities. At nonstagnation points, their level-curve tangent directions are orthogonal, and a
curve that is `C¹` on an open parameter interval `(a, b)`, lies in `S` and has constant stream
function there is tangent to the velocity; the interval may be empty.

For a `C¹` loop parametrized on `[0, 1]` and lying in `D`, continuation is represented by a
function `F` agreeing locally along the loop with holomorphic primitives on disks contained in
`D`. A continuation with `F 0 = 0` exists, and every continuation has increment `F 1 - F 0`
equal to the contour integral of `W` along the loop, which is `Γ + i Q`, where `Γ` is circulation
and `Q` is signed flux with the convention `u dy - v dx`. A nonzero period obstructs a primitive
on all of `D`. Zero net flux gives a real period; pointwise impermeability along the loop implies
zero net flux. Curves are `C¹` on their indicated parameter intervals. Loop parameter derivatives
are taken within `[0, 1]`, including one-sided endpoint derivatives. Spatial derivatives are
ambient real derivatives in the directions `1` and `I`. Loop orientation is that of increasing
parameter.

The existence of primitives on disks and on simply connected domains, their uniqueness up to a
constant, the subdomain clauses on open connected sets not contained in `D`, the continuations
along loops with their increment, and the flux clauses are derived here.

Sources:
- [D. Tong, *Fluid Mechanics* (§1.1.4, pp. 10–11)][tong2026fluids]: locally, a planar
  incompressible flow has a stream function `ψ` with `∂ψ/∂y = u` and `∂ψ/∂x = -v`, whose level
  curves are the streamlines (a single-valued stream function on the whole domain needs more than
  incompressibility).
- [D. Tong, *Fluid Mechanics* (§2.3, p. 32; §2.4, p. 42)][tong2026fluids]: an irrotational
  incompressible flow on a simply connected domain has a harmonic velocity potential, and in the
  plane a circulation round a closed curve rules out a single-valued potential.
- [H. Lamb, *Hydrodynamics* (Arts. 59, 60 and 62, pp. 62–68)][lamb1932hydrodynamics]: in a
  multiply connected region the stream function can be many-valued, its cyclic constants being
  the fluxes across the closed curves of the internal boundary; the velocity potential `φ` and
  the stream function `ψ` satisfy the Cauchy–Riemann relations, so `φ + i ψ`
  is a function of `x + i y`, and the level curves of `φ` cross those of `ψ` at right angles.
  Lamb takes the velocity to be `-∇φ` and counts the stream function with the opposite sign, so
  his complex potential is the negative of a primitive here. -/
public theorem complex_velocity_potential
    (D : Set ℂ) (hD : IsOpen D)
    (u v : ℂ → ℝ) (hu : ContDiffOn ℝ 1 u D) (hv : ContDiffOn ℝ 1 v D)
    (hIncompressible : ∀ z ∈ D, fderiv ℝ u z 1 + fderiv ℝ v z I = 0)
    (hIrrotational : ∀ z ∈ D, fderiv ℝ v z 1 - fderiv ℝ u z I = 0) :
    let W : ℂ → ℂ := fun z => (u z : ℂ) - I * (v z : ℂ)
    let V : ℂ → ℂ := fun z => (u z : ℂ) + I * (v z : ℂ)
    let Potential : Set ℂ → (ℂ → ℂ) → Prop := fun S w =>
      ∀ z ∈ S, HasDerivAt w (W z) z
    (∀ z ∈ D, fderiv ℝ W z I = I * fderiv ℝ W z 1) ∧
    DifferentiableOn ℂ W D ∧
    (IsSimplyConnected D → Complex.IsExactOn W D) ∧
    (∀ (c : ℂ) (r : ℝ), Metric.ball c r ⊆ D → Complex.IsExactOn W (Metric.ball c r)) ∧
    (∀ (S : Set ℂ), IsOpen S → IsConnected S →
      (∀ w₁ w₂ : ℂ → ℂ, Potential S w₁ → Potential S w₂ →
        ∃ C : ℂ, ∀ z ∈ S, w₁ z = w₂ z + C) ∧
      (∀ (w : ℂ → ℂ) (C : ℂ), Potential S w →
        Potential S (fun z => w z + C)) ∧
      ∀ w : ℂ → ℂ, Potential S w →
        let φ : ℂ → ℝ := fun z => (w z).re
        let ψ : ℂ → ℝ := fun z => (w z).im
        DifferentiableOn ℂ w S ∧
        InnerProductSpace.HarmonicOnNhd φ S ∧
        InnerProductSpace.HarmonicOnNhd ψ S ∧
        (∀ z ∈ S,
          fderiv ℝ φ z 1 = u z ∧ fderiv ℝ ψ z I = u z ∧
          fderiv ℝ φ z I = v z ∧ fderiv ℝ ψ z 1 = -v z ∧
          Laplacian.laplacian φ z = 0 ∧ Laplacian.laplacian ψ z = 0) ∧
        (∀ z ∈ S, W z ≠ 0 → ∀ a b : ℂ,
          fderiv ℝ φ z a = 0 → fderiv ℝ ψ z b = 0 → inner ℝ a b = 0) ∧
        (∀ (γ : ℝ → ℂ) (a b k : ℝ), ContDiffOn ℝ 1 γ (Ioo a b) →
          (∀ t ∈ Ioo a b, γ t ∈ S) → (∀ t ∈ Ioo a b, ψ (γ t) = k) →
          ∀ t ∈ Ioo a b, W (γ t) ≠ 0 →
            ∃ speed : ℝ, deriv γ t = speed • V (γ t))) ∧
    (∀ γ : ℝ → ℂ, ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) → γ 0 = γ 1 →
      let γ' : ℝ → ℂ := derivWithin γ (Icc (0 : ℝ) 1)
      let Γ : ℝ := ∫ t in (0 : ℝ)..1,
        u (γ t) * (γ' t).re + v (γ t) * (γ' t).im
      let Q : ℝ := ∫ t in (0 : ℝ)..1,
        u (γ t) * (γ' t).im - v (γ t) * (γ' t).re
      let P : ℂ := ∫ t in (0 : ℝ)..1, W (γ t) * γ' t
      let Continuation : (ℝ → ℂ) → Prop := fun F =>
        ∀ t ∈ Icc (0 : ℝ) 1, ∃ (r : ℝ) (w : ℂ → ℂ),
          0 < r ∧ Metric.ball (γ t) r ⊆ D ∧ Potential (Metric.ball (γ t) r) w ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) 1,
            |s - t| < ε → γ s ∈ Metric.ball (γ t) r ∧ F s = w (γ s)
      (∃ F : ℝ → ℂ, F 0 = 0 ∧ Continuation F) ∧
      (∀ F : ℝ → ℂ, Continuation F → F 1 - F 0 = P) ∧
      P = (Γ : ℂ) + I * (Q : ℂ) ∧
      (P ≠ 0 → ¬Complex.IsExactOn W D) ∧
      (Q = 0 → P = (Γ : ℂ)) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1,
        u (γ t) * (γ' t).im - v (γ t) * (γ' t).re = 0) → Q = 0)) := by
  intro W V Potential
  have hud : ∀ z ∈ D, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn one_ne_zero z hz).differentiableAt (hD.mem_nhds hz)
  have hvd : ∀ z ∈ D, DifferentiableAt ℝ v z := fun z hz =>
    (hv.differentiableOn one_ne_zero z hz).differentiableAt (hD.mem_nhds hz)
  have hWd : DifferentiableOn ℂ W D := fun z hz =>
    (differentiableAt_sub_I_mul (hud z hz) (hvd z hz) (hIncompressible z hz)
      (hIrrotational z hz)).differentiableWithinAt
  have hball : ∀ (c : ℂ) (r : ℝ), ball c r ⊆ D → IsExactOn W (ball c r) :=
    fun c r hcr => (hWd.mono hcr).isExactOn_ball
  refine ⟨fun z hz => fderiv_sub_I_mul_I (hud z hz) (hvd z hz) (hIncompressible z hz)
      (hIrrotational z hz), hWd, fun hsc => hWd.isExactOn_of_isSimplyConnected hD hsc,
    hball, fun S hS hSc => ⟨fun w₁ w₂ h₁ h₂ => ?_,
      fun w C hw z hz => (hw z hz).add_const C, fun w hw => potential_properties hS hw⟩,
    fun γ hγ hγD hγ01 => ?_⟩
  · -- Two primitives on a connected open set differ by a constant.
    exact hS.exists_eq_add_of_deriv_eq hSc.isPreconnected
      (fun z hz => (h₁ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h₂ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h₁ z hz).deriv.trans (h₂ z hz).deriv.symm)
  · -- Continuation of the potential along a loop, and its period.
    intro γ' Γ Q P Continuation
    have hWγ : ContinuousOn (fun t => W (γ t)) (Icc 0 1) :=
      hWd.continuousOn.comp hγ.continuousOn hγD
    have hinc : ∀ F : ℝ → ℂ, Continuation F → F 1 - F 0 = P := fun F hF =>
      sub_eq_integral_of_continuation hγ hWγ fun t ht => by
        obtain ⟨r, w, -, -, hw, hloc⟩ := hF t ht
        exact ⟨ball (γ t) r, w, hw, hloc⟩
    have hPΓQ : P = (Γ : ℂ) + I * (Q : ℂ) :=
      integral_eq_circulation_add_flux hu.continuousOn hv.continuousOn hγ hγD
    refine ⟨exists_continuation hD hball hγ hγD hWγ, hinc, hPΓQ, fun hP ⟨g, hg⟩ => hP ?_,
      fun hQ => by rw [hPΓQ, hQ]; simp, fun h0 => ?_⟩
    · -- A primitive on all of `D` gives a continuation with zero increment.
      have h := hinc (fun s => g (γ s)) fun t ht => by
        obtain ⟨r, hr, hrD, ε, hε, hγr⟩ := exists_ball_along hD hγ.continuousOn hγD ht
        exact ⟨r, g, hr, hrD, fun z hz => hg z (hrD hz), ε, hε, fun s hs hst =>
          ⟨hγr s hs hst, rfl⟩⟩
      simp only [hγ01, sub_self] at h
      exact h.symm
    · -- Pointwise impermeability gives zero flux.
      calc Q = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
            intervalIntegral.integral_congr fun t ht =>
              h0 t (by rwa [uIcc_of_le zero_le_one] at ht)
        _ = 0 := by simp

end FluidDynamics.PlanarPotentialFlow

namespace WantedExt.Physics

/-!
## E. The source's form
-/

/-- A steady `C¹` incompressible irrotational planar velocity has holomorphic complex velocity
`W = u - i v`. It has a holomorphic primitive on simply connected domains and on every contained
disk, unique up to an additive complex constant on each open connected subdomain. Every primitive
has harmonic real and imaginary parts with the velocity and stream-function derivative identities.
At nonstagnation points, their level-curve tangent directions are orthogonal, and a `C¹` curve
with constant stream function is tangent to the velocity.

For a `C¹` loop parametrized on `[0, 1]`, continuation is represented by a function `F` agreeing
locally along the loop with holomorphic primitives on disks. Such continuations exist, and every
one has increment `Γ + i Q`, where `Γ` is circulation and `Q` is signed flux with the convention
`u dy - v dx`. A nonzero period obstructs a single-valued global primitive. Zero net flux gives
a real period; pointwise impermeability along the loop implies zero net flux. Curves are `C¹`
on their indicated parameter intervals. Loop parameter derivatives are taken within `[0, 1]`,
including one-sided endpoint derivatives. Spatial derivatives are ambient real derivatives in
the directions `1` and `I`. Loop orientation is that of increasing parameter.

The result holds without the connectedness hypothesis `_hConnected` on `D`, which is part of
the source's setting: `FluidDynamics.PlanarPotentialFlow.complex_velocity_potential` proves it
for every open `D`, since each uniqueness clause assumes its own subdomain connected and simple
connectivity includes connectedness.

Sources: G. K. Batchelor, *An Introduction to Fluid Dynamics*, Cambridge University Press (1967),
Chapter 6, pp. 378–420, https://doi.org/10.1017/CBO9780511800955; L. D. Landau and E. M. Lifshitz,
*Fluid Mechanics*, 2nd edition, Pergamon Press (1987), Section 10, pp. 26–30. -/
public theorem complex_velocity_potential
    (D : Set ℂ) (hD : IsOpen D) (_hConnected : IsConnected D)
    (u v : ℂ → ℝ) (hu : ContDiffOn ℝ 1 u D) (hv : ContDiffOn ℝ 1 v D)
    (hIncompressible : ∀ z ∈ D, fderiv ℝ u z 1 + fderiv ℝ v z I = 0)
    (hIrrotational : ∀ z ∈ D, fderiv ℝ v z 1 - fderiv ℝ u z I = 0) :
    let W : ℂ → ℂ := fun z => (u z : ℂ) - I * (v z : ℂ)
    let V : ℂ → ℂ := fun z => (u z : ℂ) + I * (v z : ℂ)
    let Potential : Set ℂ → (ℂ → ℂ) → Prop := fun S w =>
      ∀ z ∈ S, HasDerivAt w (W z) z
    (∀ z ∈ D, fderiv ℝ W z I = I * fderiv ℝ W z 1) ∧
    DifferentiableOn ℂ W D ∧
    (IsSimplyConnected D → Complex.IsExactOn W D) ∧
    (∀ (c : ℂ) (r : ℝ), 0 < r → Metric.ball c r ⊆ D →
      Complex.IsExactOn W (Metric.ball c r)) ∧
    (∀ (S : Set ℂ), IsOpen S → IsConnected S → S ⊆ D →
      (∀ w₁ w₂ : ℂ → ℂ, Potential S w₁ → Potential S w₂ →
        ∃ C : ℂ, ∀ z ∈ S, w₁ z = w₂ z + C) ∧
      (∀ (w : ℂ → ℂ) (C : ℂ), Potential S w →
        Potential S (fun z => w z + C)) ∧
      ∀ w : ℂ → ℂ, Potential S w →
        let φ : ℂ → ℝ := fun z => (w z).re
        let ψ : ℂ → ℝ := fun z => (w z).im
        DifferentiableOn ℂ w S ∧
        InnerProductSpace.HarmonicOnNhd φ S ∧
        InnerProductSpace.HarmonicOnNhd ψ S ∧
        (∀ z ∈ S,
          fderiv ℝ φ z 1 = u z ∧ fderiv ℝ ψ z I = u z ∧
          fderiv ℝ φ z I = v z ∧ fderiv ℝ ψ z 1 = -v z ∧
          Laplacian.laplacian φ z = 0 ∧ Laplacian.laplacian ψ z = 0) ∧
        (∀ z ∈ S, W z ≠ 0 → ∀ a b : ℂ,
          fderiv ℝ φ z a = 0 → fderiv ℝ ψ z b = 0 → inner ℝ a b = 0) ∧
        (∀ (γ : ℝ → ℂ) (a b k : ℝ), a < b → ContDiffOn ℝ 1 γ (Ioo a b) →
          (∀ t ∈ Ioo a b, γ t ∈ S) → (∀ t ∈ Ioo a b, ψ (γ t) = k) →
          ∀ t ∈ Ioo a b, W (γ t) ≠ 0 →
            ∃ speed : ℝ, deriv γ t = speed • V (γ t))) ∧
    (∀ γ : ℝ → ℂ, ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) → γ 0 = γ 1 →
      let γ' : ℝ → ℂ := derivWithin γ (Icc (0 : ℝ) 1)
      let Γ : ℝ := ∫ t in (0 : ℝ)..1,
        u (γ t) * (γ' t).re + v (γ t) * (γ' t).im
      let Q : ℝ := ∫ t in (0 : ℝ)..1,
        u (γ t) * (γ' t).im - v (γ t) * (γ' t).re
      let P : ℂ := ∫ t in (0 : ℝ)..1, W (γ t) * γ' t
      let Continuation : (ℝ → ℂ) → Prop := fun F =>
        ∀ t ∈ Icc (0 : ℝ) 1, ∃ (r : ℝ) (w : ℂ → ℂ),
          0 < r ∧ Metric.ball (γ t) r ⊆ D ∧ Potential (Metric.ball (γ t) r) w ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) 1,
            |s - t| < ε → γ s ∈ Metric.ball (γ t) r ∧ F s = w (γ s)
      (∃ F : ℝ → ℂ, F 0 = 0 ∧ Continuation F) ∧
      (∀ F : ℝ → ℂ, Continuation F → F 1 - F 0 = P) ∧
      P = (Γ : ℂ) + I * (Q : ℂ) ∧
      (P ≠ 0 → ¬Complex.IsExactOn W D) ∧
      (Q = 0 → P = (Γ : ℂ)) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1,
        u (γ t) * (γ' t).im - v (γ t) * (γ' t).re = 0) → Q = 0)) := by
  intro W V Potential
  obtain ⟨hCR, hW, hsc, hball, hS, hloop⟩ :=
    FluidDynamics.PlanarPotentialFlow.complex_velocity_potential D hD u v hu hv hIncompressible
      hIrrotational
  refine ⟨hCR, hW, hsc, fun c r _ hcr => hball c r hcr, fun S hS' hSc _ => ?_, hloop⟩
  obtain ⟨huniq, hconst, hpot⟩ := hS S hS' hSc
  refine ⟨huniq, hconst, fun w hw => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hpot w hw
  exact ⟨h₁, h₂, h₃, h₄, h₅, fun γ a b k _ => h₆ γ a b k⟩

end WantedExt.Physics
