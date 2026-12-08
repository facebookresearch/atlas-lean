/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MemoryDrivenSVQI
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Crossing direction of purely imaginary roots for the memory-driven SVQI model

The characteristic function `charFun`, the coefficients `CharCoeffs` and the crossing function
`crossingFun` are those of `Domains.Biology.Epidemiology.MemoryDrivenSVQI`. For `L > 0`, `w > 0`
and `(B₂ (i w)² + B₁ (i w) + B₀) (1 - e^(-i w L)) ≠ 0`, a differentiable branch `ζ(T)` of roots
of `charFun c L T` through `i w` crosses the imaginary axis in the direction of `K'(w²)`:
`Re ζ' > 0` if `K'(w²) > 0` and `Re ζ' < 0` if `K'(w²) < 0`.

## Main results

* `re_deriv_root_sign`: the crossing direction of purely imaginary roots.

## References

* M. Bouziane, S. Bercisse, A. Chekroun and S. Girel, *How delay, isolation and vaccination
  shape epidemic waves: a bifurcation approach in mathematical epidemiology*, arXiv:2603.24107v1
  (2026), Section 6, Proposition 8.
-/

namespace Domains.Biology.Epidemiology.MemoryDrivenSVQIReDerivRootSign

open Filter
open scoped Topology ComplexConjugate
open Domains.Biology.Epidemiology.MemoryDrivenSVQI

/-- The quartic part of the characteristic function. -/
private noncomputable def P1 (c : CharCoeffs) (z : ℂ) : ℂ :=
  z ^ 4 + c.A₃ * z ^ 3 + c.A₂ * z ^ 2 + c.A₁ * z + c.A₀

/-- The delayed polynomial part of the characteristic function. -/
private noncomputable def Qp (c : CharCoeffs) (z : ℂ) : ℂ :=
  c.B₂ * z ^ 2 + c.B₁ * z + c.B₀

/-- The kernel quotient `(1 - e^(-z L)) / (z L)`. -/
private noncomputable def Rf (L : ℝ) (z : ℂ) : ℂ :=
  (1 - Complex.exp (-z * L)) / (z * L)

/-- The full delayed part of the characteristic function. -/
private noncomputable def P2 (c : CharCoeffs) (L : ℝ) (z : ℂ) : ℂ :=
  Qp c z * Rf L z

private theorem hasDerivAt_pow2 (z : ℂ) : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by
  have h := (hasDerivAt_id z).pow 2
  have hval : (2 : ℂ) * z = ↑2 * id z ^ (2 - 1) * 1 := by simp
  rw [hval]
  exact h

private theorem hasDerivAt_pow3 (z : ℂ) : HasDerivAt (fun z : ℂ => z ^ 3) (3 * z ^ 2) z := by
  have h := (hasDerivAt_id z).pow 3
  have hval : (3 : ℂ) * z ^ 2 = ↑3 * id z ^ (3 - 1) * 1 := by simp
  rw [hval]
  exact h

private theorem hasDerivAt_pow4 (z : ℂ) : HasDerivAt (fun z : ℂ => z ^ 4) (4 * z ^ 3) z := by
  have h := (hasDerivAt_id z).pow 4
  have hval : (4 : ℂ) * z ^ 3 = ↑4 * id z ^ (4 - 1) * 1 := by simp
  rw [hval]
  exact h

private theorem hasDerivAt_P1 (c : CharCoeffs) (z : ℂ) :
    HasDerivAt (P1 c) (4 * z ^ 3 + 3 * c.A₃ * z ^ 2 + 2 * c.A₂ * z + c.A₁) z := by
  have h3 := HasDerivAt.const_mul (c.A₃ : ℂ) (hasDerivAt_pow3 z)
  have h2 := HasDerivAt.const_mul (c.A₂ : ℂ) (hasDerivAt_pow2 z)
  have h1 : HasDerivAt (fun z : ℂ => (c.A₁ : ℂ) * z) ((c.A₁ : ℂ) * 1) z :=
    HasDerivAt.const_mul (c.A₁ : ℂ) (hasDerivAt_id z)
  have h0 : HasDerivAt (fun _ : ℂ => (c.A₀ : ℂ)) 0 z := hasDerivAt_const z _
  have h := ((((hasDerivAt_pow4 z).add h3).add h2).add h1).add h0
  have hval : (4 : ℂ) * z ^ 3 + 3 * c.A₃ * z ^ 2 + 2 * c.A₂ * z + c.A₁ =
      4 * z ^ 3 + (c.A₃ : ℂ) * (3 * z ^ 2) + (c.A₂ : ℂ) * (2 * z) + (c.A₁ : ℂ) * 1 + 0 := by
    ring
  rw [hval]
  exact h

private theorem hasDerivAt_Qp (c : CharCoeffs) (z : ℂ) :
    HasDerivAt (Qp c) (2 * c.B₂ * z + c.B₁) z := by
  have h2 := HasDerivAt.const_mul (c.B₂ : ℂ) (hasDerivAt_pow2 z)
  have h1 : HasDerivAt (fun z : ℂ => (c.B₁ : ℂ) * z) ((c.B₁ : ℂ) * 1) z :=
    HasDerivAt.const_mul (c.B₁ : ℂ) (hasDerivAt_id z)
  have h0 : HasDerivAt (fun _ : ℂ => (c.B₀ : ℂ)) 0 z := hasDerivAt_const z _
  have h := ((h2.add h1).add h0)
  have hval : (2 : ℂ) * c.B₂ * z + c.B₁ = (c.B₂ : ℂ) * (2 * z) + (c.B₁ : ℂ) * 1 + 0 := by ring
  rw [hval]
  exact h

/-- Specialization of Mathlib's `HasDerivAt.norm_sq` to `F = ℂ`, via
`Complex.normSq_eq_norm_sq` and `Complex.inner`. -/
private theorem hasDerivAt_normSq {g : ℝ → ℂ} {g' : ℂ} {w : ℝ} (hg : HasDerivAt g g' w) :
    HasDerivAt (fun w => Complex.normSq (g w)) (2 * (conj (g w) * g').re) w := by
  have hre : HasDerivAt (fun w => (g w).re) (g'.re) w :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt w hg
  have him : HasDerivAt (fun w => (g w).im) (g'.im) w :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt w hg
  have h2 : HasDerivAt (fun w => (g w).re * (g w).re + (g w).im * (g w).im)
      ((g'.re) * (g w).re + (g w).re * (g'.re) + ((g'.im) * (g w).im + (g w).im * (g'.im))) w :=
    (hre.mul hre).add (him.mul him)
  have hfun : (fun w => (g w).re * (g w).re + (g w).im * (g w).im) =
      (fun w => ‖g w‖ ^ 2) := by
    ext w
    simp only [Complex.sq_norm, Complex.normSq_apply]
  rw [hfun] at h2
  have hval : (g'.re) * (g w).re + (g w).re * (g'.re) + ((g'.im) * (g w).im + (g w).im * (g'.im)) =
      2 * inner ℝ (g w) g' := by
    rw [Complex.inner]
    simp
    ring
  rw [hval] at h2
  have hval2 : 2 * inner ℝ (g w) g' = 2 * (conj (g w) * g').re := by
    rw [Complex.inner, mul_comm g' (conj (g w))]
  rw [hval2] at h2
  simpa only [← Complex.normSq_eq_norm_sq] using h2

private theorem hasDerivAt_sqrtI {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => ((√x : ℝ) : ℂ) * Complex.I)
      (((1 / (2 * √x) : ℝ) : ℂ) * Complex.I) x := by
  have h := Real.hasDerivAt_sqrt hx
  have h2 := h.ofReal_comp.mul_const Complex.I
  exact h2

private theorem hasDerivAt_Rf {L : ℝ} {z : ℂ} (h : z * L ≠ 0) :
    HasDerivAt (Rf L)
      ((Complex.exp (-z * L) * L * (z * L) - (1 - Complex.exp (-z * L)) * L) / (z * L) ^ 2) z := by
  have hD : HasDerivAt (fun z : ℂ => z * (L : ℂ)) (1 * (L : ℂ)) z :=
    (hasDerivAt_id z).mul_const (L : ℂ)
  have hu : HasDerivAt (fun z : ℂ => -z * (L : ℂ)) (-1 * (L : ℂ)) z :=
    (hasDerivAt_id z).neg.mul_const (L : ℂ)
  have hE : HasDerivAt (fun z : ℂ => Complex.exp (-z * (L : ℂ)))
      (Complex.exp (-z * (L : ℂ)) * (-1 * (L : ℂ))) z := hu.cexp
  have hN : HasDerivAt (fun z : ℂ => 1 - Complex.exp (-z * (L : ℂ)))
      (-(Complex.exp (-z * (L : ℂ)) * (-1 * (L : ℂ)))) z := hE.const_sub 1
  have h := hN.div hD h
  have hnum : Complex.exp (-z * (L : ℂ)) * (L : ℂ) * (z * (L : ℂ)) -
        (1 - Complex.exp (-z * (L : ℂ))) * (L : ℂ) =
      -(Complex.exp (-z * (L : ℂ)) * (-1 * (L : ℂ))) * (z * (L : ℂ)) -
        (1 - Complex.exp (-z * (L : ℂ))) * (1 * (L : ℂ)) := by ring
  rw [hnum]
  exact h

private theorem hasDerivAt_P2 (c : CharCoeffs) {L : ℝ} {z : ℂ} (h : z * L ≠ 0) :
    HasDerivAt (P2 c L)
      ((2 * c.B₂ * z + c.B₁) * Rf L z +
        Qp c z * ((Complex.exp (-z * L) * L * (z * L) - (1 - Complex.exp (-z * L)) * L) /
          (z * L) ^ 2)) z :=
  (hasDerivAt_Qp c z).mul (hasDerivAt_Rf h)

/-- The squared modulus of the quartic part on the imaginary axis. -/
private noncomputable def S1 (c : CharCoeffs) (x : ℝ) : ℝ :=
  Complex.normSq (P1 c (((√x : ℝ) : ℂ) * Complex.I))

/-- The squared modulus of the delayed part on the imaginary axis. -/
private noncomputable def S2 (c : CharCoeffs) (L x : ℝ) : ℝ :=
  Complex.normSq (P2 c L (((√x : ℝ) : ℂ) * Complex.I))

private theorem crossingFun_eq_factor (c : CharCoeffs) (L : ℝ) (hL : 0 < L) {x : ℝ} (hx : 0 < x) :
    crossingFun c L x = x * (S1 c x - S2 c L x) := by
  have h := crossingFun_sq c (Real.sqrt_pos.2 hx) hL
  rw [Real.sq_sqrt hx.le, Complex.sq_norm, Complex.sq_norm] at h
  simp only [S1, S2, P1, P2, Qp, Rf]
  exact h

private theorem ne_ofReal_mul_I {w : ℝ} (hw : w ≠ 0) : (w : ℂ) * Complex.I ≠ 0 := by
  intro hcon
  apply hw
  have him := congrArg Complex.im hcon
  simpa using him

private theorem normSq_comp_sqrt_value (P P' : ℂ) (w : ℝ) (hw : w ≠ 0) :
    2 * (conj P * (P' * (((1 / (2 * w) : ℝ) : ℂ) * Complex.I))).re =
      2 * (conj P * Complex.I * P').re / (2 * w) := by
  have hw2 : (2 : ℝ) * w ≠ 0 := mul_ne_zero two_ne_zero hw
  have key : (conj P * (P' * (((1 / (2 * w) : ℝ) : ℂ) * Complex.I))).re =
      (1 / (2 * w)) * (conj P * Complex.I * P').re := by
    simp
    ring
  rw [key]
  field_simp

private theorem hasDerivAt_S1 (c : CharCoeffs) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (S1 c)
      (2 * (conj (P1 c ((w : ℂ) * Complex.I)) * Complex.I *
        (4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
          2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁)).re / (2 * w)) (w ^ 2) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hw2sq : √(w ^ 2) = w := Real.sqrt_sq hw.le
  have hu : HasDerivAt (fun x : ℝ => ((√x : ℝ) : ℂ) * Complex.I)
      ((((1 / (2 * √(w ^ 2)) : ℝ) : ℂ)) * Complex.I) (w ^ 2) :=
    hasDerivAt_sqrtI (pow_ne_zero 2 hw0)
  rw [hw2sq] at hu
  have huw : (((√(w ^ 2) : ℝ)) : ℂ) * Complex.I = (w : ℂ) * Complex.I := by rw [hw2sq]
  have hP := ((hasDerivAt_P1 c _).comp (w ^ 2) hu)
  rw [huw] at hP
  have hS := hasDerivAt_normSq hP
  simp only [Function.comp_apply] at hS
  rw [huw] at hS
  have hval := normSq_comp_sqrt_value (P1 c ((w : ℂ) * Complex.I))
    (4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
      2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁) w hw0
  rw [← hval]
  exact hS

private theorem hasDerivAt_S2 (c : CharCoeffs) (L : ℝ) (hL : L ≠ 0) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (S2 c L)
      (2 * (conj (P2 c L ((w : ℂ) * Complex.I)) * Complex.I *
        ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
          Qp c ((w : ℂ) * Complex.I) *
            ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
              (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
              (((w : ℂ) * Complex.I) * L) ^ 2))).re / (2 * w)) (w ^ 2) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hw2sq : √(w ^ 2) = w := Real.sqrt_sq hw.le
  have hu : HasDerivAt (fun x : ℝ => ((√x : ℝ) : ℂ) * Complex.I)
      ((((1 / (2 * √(w ^ 2)) : ℝ) : ℂ)) * Complex.I) (w ^ 2) :=
    hasDerivAt_sqrtI (pow_ne_zero 2 hw0)
  rw [hw2sq] at hu
  have huw : (((√(w ^ 2) : ℝ)) : ℂ) * Complex.I = (w : ℂ) * Complex.I := by rw [hw2sq]
  have hzL : ((((√(w ^ 2) : ℝ)) : ℂ) * Complex.I) * (L : ℂ) ≠ 0 := by
    rw [hw2sq]
    exact mul_ne_zero (ne_ofReal_mul_I hw0) (by exact_mod_cast hL)
  have hP := ((hasDerivAt_P2 c hzL).comp (w ^ 2) hu)
  rw [huw] at hP
  have hS := hasDerivAt_normSq hP
  simp only [Function.comp_apply] at hS
  rw [huw] at hS
  have hval := normSq_comp_sqrt_value (P2 c L ((w : ℂ) * Complex.I))
    ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
      Qp c ((w : ℂ) * Complex.I) *
        ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
          (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
          (((w : ℂ) * Complex.I) * L) ^ 2)) w hw0
  rw [← hval]
  exact hS

private theorem deriv_crossingFun_eq (c : CharCoeffs) {L w : ℝ} (hL : 0 < L) (hw : 0 < w)
    (hKw0 : crossingFun c L (w ^ 2) = 0) :
    deriv (crossingFun c L) (w ^ 2) = (w / 2) *
      (2 * (conj (P1 c ((w : ℂ) * Complex.I)) * Complex.I *
        (4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
          2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁)).re -
        2 * (conj (P2 c L ((w : ℂ) * Complex.I)) * Complex.I *
          ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
            Qp c ((w : ℂ) * Complex.I) *
              ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
                (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
                (((w : ℂ) * Complex.I) * L) ^ 2))).re) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hw2 : (2 : ℝ) * w ≠ 0 := mul_ne_zero two_ne_zero hw0
  have hw2pos : (0 : ℝ) < w ^ 2 := pow_pos hw 2
  have hw2ne : w ^ 2 ≠ 0 := ne_of_gt hw2pos
  have hpos : ∀ᶠ x in 𝓝 (w ^ 2), 0 < x := eventually_gt_nhds hw2pos
  have hderiv : deriv (fun x => x * (S1 c x - S2 c L x)) (w ^ 2) =
      deriv (crossingFun c L) (w ^ 2) :=
    Filter.EventuallyEq.deriv_eq
      (hpos.mono (fun x hx => (crossingFun_eq_factor c L hL hx).symm))
  have hS1 := (hasDerivAt_S1 c hw).differentiableAt
  have hS2 := (hasDerivAt_S2 c L (ne_of_gt hL) hw).differentiableAt
  have hSS0 : S1 c (w ^ 2) - S2 c L (w ^ 2) = 0 := by
    have h1 := crossingFun_eq_factor c L hL hw2pos
    rw [hKw0] at h1
    have h2 : w ^ 2 * (S1 c (w ^ 2) - S2 c L (w ^ 2)) = 0 := h1.symm
    exact (mul_eq_zero.mp h2).resolve_left hw2ne
  have e1 : deriv (fun x => x * (S1 c x - S2 c L x)) (w ^ 2) =
      deriv id (w ^ 2) * (S1 c (w ^ 2) - S2 c L (w ^ 2)) +
        (w ^ 2) * deriv (S1 c - S2 c L) (w ^ 2) :=
    deriv_mul differentiableAt_id (hS1.sub hS2)
  have e2 : deriv (S1 c - S2 c L) (w ^ 2) = deriv (S1 c) (w ^ 2) - deriv (S2 c L) (w ^ 2) :=
    deriv_sub hS1 hS2
  have e3 : deriv (S1 c) (w ^ 2) =
      2 * (conj (P1 c ((w : ℂ) * Complex.I)) * Complex.I *
        (4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
          2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁)).re / (2 * w) :=
    (hasDerivAt_S1 c hw).deriv
  have e4 : deriv (S2 c L) (w ^ 2) =
      2 * (conj (P2 c L ((w : ℂ) * Complex.I)) * Complex.I *
        ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
          Qp c ((w : ℂ) * Complex.I) *
            ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
              (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
              (((w : ℂ) * Complex.I) * L) ^ 2))).re / (2 * w) :=
    (hasDerivAt_S2 c L (ne_of_gt hL) hw).deriv
  rw [← hderiv, e1, deriv_id, e2, e3, e4, hSS0]
  field_simp
  ring

private theorem key_re_identity {P₁ P₂ P₁' P₂' E₀ ζ : ℂ} {T₀ w Nsq : ℝ}
    (hPE : P₂ * E₀ = -P₁) (hE1 : E₀ * conj E₀ = 1) (hN : P₂ * conj P₂ = Nsq)
    (hζ : ζ = (w : ℂ) * Complex.I) :
    ((P₁' + P₂' * E₀ - T₀ * P₂ * E₀) * conj (ζ * P₂ * E₀)).re =
      (w / 2) * (2 * (conj P₁ * Complex.I * P₁').re - 2 * (conj P₂ * Complex.I * P₂').re) := by
  have hc : conj P₂ * conj E₀ = -conj P₁ := by rw [← map_mul, hPE, map_neg]
  have hconjζ : conj ζ = -ζ := by
    rw [hζ, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have t1 : P₁' * (conj ζ * conj P₂ * conj E₀) = P₁' * conj ζ * (-conj P₁) := by
    linear_combination (P₁' * conj ζ) * hc
  have t2 : (P₂' * E₀) * (conj ζ * conj P₂ * conj E₀) = P₂' * conj ζ * conj P₂ := by
    linear_combination (P₂' * conj ζ * conj P₂) * hE1
  have t3v : (T₀ * P₂ * E₀) * (conj ζ * conj P₂ * conj E₀) = conj ζ * T₀ * Nsq := by
    have t3 : (T₀ * P₂ * E₀) * (conj ζ * conj P₂ * conj E₀) =
        conj ζ * (T₀ * (P₂ * conj P₂) * (E₀ * conj E₀)) := by ring
    rw [t3, hN, hE1]
    ring
  have hM : (P₁' + P₂' * E₀ - T₀ * P₂ * E₀) * conj (ζ * P₂ * E₀) =
      P₁' * conj ζ * (-conj P₁) + P₂' * conj ζ * conj P₂ - conj ζ * T₀ * Nsq := by
    have e1 : conj (ζ * P₂ * E₀) = conj ζ * conj P₂ * conj E₀ := by rw [map_mul, map_mul]
    rw [e1]
    linear_combination t1 + t2 - t3v
  rw [hM, hconjζ, hζ]
  simp
  ring

/-- **Crossing direction of purely imaginary roots.** For `L > 0`, `w > 0` and
`(B₂ (i w)² + B₁ (i w) + B₀) (1 - e^(-i w L)) ≠ 0`, let `ζ` be differentiable at `T₀` with
derivative `ζ'`, with `ζ(T₀) = i w` and `ζ(T)` a root of `charFun c L T` for every `T` near `T₀`.
If `K'(w²) > 0` then `Re ζ' > 0`, and if `K'(w²) < 0` then `Re ζ' < 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, Proposition 8. -/
public theorem re_deriv_root_sign (c : CharCoeffs) {L w T₀ : ℝ} (hL : 0 < L) (hw : 0 < w)
    (hB : (c.B₂ * (w * Complex.I) ^ 2 + c.B₁ * (w * Complex.I) + c.B₀) *
      (1 - Complex.exp (-(w * Complex.I) * L)) ≠ 0)
    {ζ : ℝ → ℂ} {ζ' : ℂ} (hζ : HasDerivAt ζ ζ' T₀)
    (hroot : ∀ᶠ T in 𝓝 T₀, charFun c L T (ζ T) = 0) (hζ₀ : ζ T₀ = w * Complex.I) :
    (0 < deriv (crossingFun c L) (w ^ 2) → 0 < ζ'.re) ∧
      (deriv (crossingFun c L) (w ^ 2) < 0 → ζ'.re < 0) := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0
  have hiw : (w : ℂ) * Complex.I ≠ 0 := ne_ofReal_mul_I hw0
  have hiwL : (w : ℂ) * Complex.I * (L : ℂ) ≠ 0 := mul_ne_zero hiw hLc
  have h0T : charFun c L T₀ (ζ T₀) = 0 := hroot.self_of_nhds
  rw [hζ₀] at h0T
  have hP₂ : P2 c L ((w : ℂ) * Complex.I) ≠ 0 := by
    simp only [P2, Qp, Rf]
    rw [← mul_div_assoc]
    exact div_ne_zero hB hiwL
  have hE₀ : Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hnormE₀ : ‖Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))‖ = 1 := by
    have harg : -((w : ℂ) * Complex.I) * (T₀ : ℂ) = (((-(w * T₀) : ℝ)) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hPE : P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) =
      -P1 c ((w : ℂ) * Complex.I) := by
    have h0 := h0T
    simp only [charFun] at h0
    simp only [P1, P2, Qp, Rf]
    linear_combination h0
  have hnorm : ‖P1 c ((w : ℂ) * Complex.I)‖ = ‖P2 c L ((w : ℂ) * Complex.I)‖ := by
    have h1 : P1 c ((w : ℂ) * Complex.I) =
        -(P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) := by
      linear_combination hPE
    rw [h1, norm_neg, norm_mul, hnormE₀, mul_one]
  have hKw0 : crossingFun c L (w ^ 2) = 0 := by
    rw [crossingFun_sq c hw hL]
    change w ^ 2 * (‖P1 c ((w : ℂ) * Complex.I)‖ ^ 2 - ‖P2 c L ((w : ℂ) * Complex.I)‖ ^ 2) = 0
    rw [hnorm, sub_self, mul_zero]
  have hid : HasDerivAt (fun T : ℝ => (T : ℂ)) (1 : ℂ) T₀ :=
    HasDerivAt.comp_ofReal (e := id) (hasDerivAt_id _)
  have hP1T : HasDerivAt (fun T : ℝ => P1 c (ζ T))
      ((4 * (ζ T₀) ^ 3 + 3 * c.A₃ * (ζ T₀) ^ 2 + 2 * c.A₂ * (ζ T₀) + c.A₁) * ζ') T₀ :=
    (hasDerivAt_P1 c (ζ T₀)).comp T₀ hζ
  have hzLT₀ : (ζ T₀) * (L : ℂ) ≠ 0 := by
    rw [hζ₀]
    exact hiwL
  have hP2T : HasDerivAt (fun T : ℝ => P2 c L (ζ T))
      (((2 * c.B₂ * (ζ T₀) + c.B₁) * Rf L (ζ T₀) +
        Qp c (ζ T₀) * ((Complex.exp (-(ζ T₀) * L) * L * ((ζ T₀) * L) -
          (1 - Complex.exp (-(ζ T₀) * L)) * L) / ((ζ T₀) * L) ^ 2)) * ζ') T₀ :=
    (hasDerivAt_P2 c hzLT₀).comp T₀ hζ
  have hmul : HasDerivAt (fun T : ℝ => -(ζ T) * (T : ℂ)) (-(ζ' * (T₀ : ℂ) + ζ T₀)) T₀ := by
    have hraw := hζ.neg.mul hid
    have hval : -(ζ' * (T₀ : ℂ) + ζ T₀) = (-ζ') * (T₀ : ℂ) + (-(ζ T₀)) * 1 := by ring
    rw [hval]
    exact hraw
  have hET : HasDerivAt (fun T : ℝ => Complex.exp (-(ζ T) * (T : ℂ)))
      (Complex.exp (-(ζ T₀) * (T₀ : ℂ)) * (-(ζ' * (T₀ : ℂ) + ζ T₀))) T₀ := hmul.cexp
  have hprod : HasDerivAt (fun T : ℝ => P2 c L (ζ T) * Complex.exp (-(ζ T) * (T : ℂ)))
      ((((2 * c.B₂ * (ζ T₀) + c.B₁) * Rf L (ζ T₀) +
        Qp c (ζ T₀) * ((Complex.exp (-(ζ T₀) * L) * L * ((ζ T₀) * L) -
          (1 - Complex.exp (-(ζ T₀) * L)) * L) / ((ζ T₀) * L) ^ 2)) * ζ') *
        Complex.exp (-(ζ T₀) * (T₀ : ℂ)) +
        P2 c L (ζ T₀) * (Complex.exp (-(ζ T₀) * (T₀ : ℂ)) * (-(ζ' * (T₀ : ℂ) + ζ T₀)))) T₀ :=
    hP2T.mul hET
  have hH : HasDerivAt (fun T : ℝ => charFun c L T (ζ T))
      ((4 * (ζ T₀) ^ 3 + 3 * c.A₃ * (ζ T₀) ^ 2 + 2 * c.A₂ * (ζ T₀) + c.A₁) * ζ' +
        ((((2 * c.B₂ * (ζ T₀) + c.B₁) * Rf L (ζ T₀) +
          Qp c (ζ T₀) * ((Complex.exp (-(ζ T₀) * L) * L * ((ζ T₀) * L) -
            (1 - Complex.exp (-(ζ T₀) * L)) * L) / ((ζ T₀) * L) ^ 2)) * ζ') *
          Complex.exp (-(ζ T₀) * (T₀ : ℂ)) +
          P2 c L (ζ T₀) * (Complex.exp (-(ζ T₀) * (T₀ : ℂ)) * (-(ζ' * (T₀ : ℂ) + ζ T₀))))) T₀ := by
    change HasDerivAt ((fun T : ℝ => P1 c (ζ T)) +
        fun T : ℝ => P2 c L (ζ T) * Complex.exp (-(ζ T) * T))
      ((4 * (ζ T₀) ^ 3 + 3 * c.A₃ * (ζ T₀) ^ 2 + 2 * c.A₂ * (ζ T₀) + c.A₁) * ζ' +
        ((((2 * c.B₂ * (ζ T₀) + c.B₁) * Rf L (ζ T₀) +
          Qp c (ζ T₀) * ((Complex.exp (-(ζ T₀) * L) * L * ((ζ T₀) * L) -
            (1 - Complex.exp (-(ζ T₀) * L)) * L) / ((ζ T₀) * L) ^ 2)) * ζ') *
          Complex.exp (-(ζ T₀) * (T₀ : ℂ)) +
          P2 c L (ζ T₀) * (Complex.exp (-(ζ T₀) * (T₀ : ℂ)) * (-(ζ' * (T₀ : ℂ) + ζ T₀))))) T₀
    exact hP1T.add hprod
  have hH0 : (4 * (ζ T₀) ^ 3 + 3 * c.A₃ * (ζ T₀) ^ 2 + 2 * c.A₂ * (ζ T₀) + c.A₁) * ζ' +
      ((((2 * c.B₂ * (ζ T₀) + c.B₁) * Rf L (ζ T₀) +
        Qp c (ζ T₀) * ((Complex.exp (-(ζ T₀) * L) * L * ((ζ T₀) * L) -
          (1 - Complex.exp (-(ζ T₀) * L)) * L) / ((ζ T₀) * L) ^ 2)) * ζ') *
        Complex.exp (-(ζ T₀) * (T₀ : ℂ)) +
        P2 c L (ζ T₀) * (Complex.exp (-(ζ T₀) * (T₀ : ℂ)) * (-(ζ' * (T₀ : ℂ) + ζ T₀)))) = 0 := by
    have h1 : deriv (fun T : ℝ => charFun c L T (ζ T)) T₀ =
        (4 * (ζ T₀) ^ 3 + 3 * c.A₃ * (ζ T₀) ^ 2 + 2 * c.A₂ * (ζ T₀) + c.A₁) * ζ' +
          ((((2 * c.B₂ * (ζ T₀) + c.B₁) * Rf L (ζ T₀) +
            Qp c (ζ T₀) * ((Complex.exp (-(ζ T₀) * L) * L * ((ζ T₀) * L) -
              (1 - Complex.exp (-(ζ T₀) * L)) * L) / ((ζ T₀) * L) ^ 2)) * ζ') *
            Complex.exp (-(ζ T₀) * (T₀ : ℂ)) +
            P2 c L (ζ T₀) * (Complex.exp (-(ζ T₀) * (T₀ : ℂ)) * (-(ζ' * (T₀ : ℂ) + ζ T₀)))) :=
      hH.deriv
    have h2 : deriv (fun T : ℝ => charFun c L T (ζ T)) T₀ = 0 := by
      have heq : (fun T : ℝ => charFun c L T (ζ T)) =ᶠ[𝓝 T₀] 0 := hroot
      simpa using heq.deriv_eq
    exact h1.symm.trans h2
  rw [hζ₀] at hH0
  have hkey : (4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
      2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁ +
      ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
        Qp c ((w : ℂ) * Complex.I) *
          ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
            (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
            (((w : ℂ) * Complex.I) * L) ^ 2)) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) -
      T₀ * P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) * ζ' =
      (w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) := by
    linear_combination hH0
  have hRHSne : (w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
      Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hiw hP₂) hE₀
  have hζ'ne : ζ' ≠ 0 := by
    intro hcon
    rw [hcon, mul_zero] at hkey
    exact hRHSne hkey.symm
  have hV : ζ'⁻¹ * ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
      Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) =
      4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
        2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁ +
        ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
          Qp c ((w : ℂ) * Complex.I) *
            ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
              (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
              (((w : ℂ) * Complex.I) * L) ^ 2)) *
          Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) -
        T₀ * P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) := by
    have h1 : ζ'⁻¹ * ((4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
        2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁ +
        ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
          Qp c ((w : ℂ) * Complex.I) *
            ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
              (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
              (((w : ℂ) * Complex.I) * L) ^ 2)) *
          Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) -
        T₀ * P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) * ζ') =
        (4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
          2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁ +
          ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
            Qp c ((w : ℂ) * Complex.I) *
              ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
                (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
                (((w : ℂ) * Complex.I) * L) ^ 2)) *
            Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) -
          T₀ * P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) *
          (ζ'⁻¹ * ζ') := by ring
    rw [← hkey, h1, inv_mul_cancel₀ hζ'ne, mul_one]
  have hVeq : ζ'⁻¹ = (4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
      2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁ +
      ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
        Qp c ((w : ℂ) * Complex.I) *
          ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
            (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
            (((w : ℂ) * Complex.I) * L) ^ 2)) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) -
      T₀ * P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) *
      (conj ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) *
        (((Complex.normSq ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
          Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))))⁻¹ : ℝ) : ℂ)) := by
    have hinv : ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)))⁻¹ =
        conj ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
          Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) *
          (((Complex.normSq ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
            Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))))⁻¹ : ℝ) : ℂ) :=
      Complex.inv_def _
    have h2 : ζ'⁻¹ = (ζ'⁻¹ * ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)))) *
        ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
          Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hRHSne, mul_one]
    rw [h2, hV, hinv]
  have hMnorm : Complex.normSq ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
      Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) =
      w ^ 2 * Complex.normSq (P1 c ((w : ℂ) * Complex.I)) := by
    have hζn : Complex.normSq ((w : ℂ) * Complex.I) = w ^ 2 := by
      rw [map_mul, Complex.normSq_ofReal, Complex.normSq_I]
      ring
    have hEn : Complex.normSq (Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) = 1 := by
      rw [← Complex.sq_norm, hnormE₀, one_pow]
    have hPn : Complex.normSq (P2 c L ((w : ℂ) * Complex.I)) =
        Complex.normSq (P1 c ((w : ℂ) * Complex.I)) := by
      rw [← Complex.sq_norm, ← Complex.sq_norm, hnorm]
    rw [map_mul, map_mul]
    rw [hζn, hPn, hEn, mul_one]
  have hVre : (ζ'⁻¹).re = ((4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
      2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁ +
      ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
        Qp c ((w : ℂ) * Complex.I) *
          ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
            (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
            (((w : ℂ) * Complex.I) * L) ^ 2)) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) -
      T₀ * P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) *
      conj ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)))).re /
      (w ^ 2 * Complex.normSq (P1 c ((w : ℂ) * Complex.I))) := by
    have e : (ζ'⁻¹).re = ((4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
        2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁ +
        ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
          Qp c ((w : ℂ) * Complex.I) *
            ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
              (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
              (((w : ℂ) * Complex.I) * L) ^ 2)) *
          Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) -
        T₀ * P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) *
        conj ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
          Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)))).re * (w ^ 2 *
        Complex.normSq (P1 c ((w : ℂ) * Complex.I)))⁻¹ := by
      rw [hVeq, hMnorm]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [e]
    exact (div_eq_mul_inv _ _).symm
  have hEn2 : Complex.normSq (Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) = 1 := by
    rw [← Complex.sq_norm, hnormE₀, one_pow]
  have hPn2 : Complex.normSq (P2 c L ((w : ℂ) * Complex.I)) =
      Complex.normSq (P1 c ((w : ℂ) * Complex.I)) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, hnorm]
  have hE1 : Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) *
      conj (Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) = 1 := by
    simpa [Complex.mul_conj] using hEn2
  have hN : P2 c L ((w : ℂ) * Complex.I) * conj (P2 c L ((w : ℂ) * Complex.I)) =
      Complex.normSq (P1 c ((w : ℂ) * Complex.I)) := by
    simpa [Complex.mul_conj] using hPn2
  have hX : ((4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
      2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁ +
      ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
        Qp c ((w : ℂ) * Complex.I) *
          ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
            (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
            (((w : ℂ) * Complex.I) * L) ^ 2)) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)) -
      T₀ * P2 c L ((w : ℂ) * Complex.I) * Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ))) *
      conj ((w : ℂ) * Complex.I * P2 c L ((w : ℂ) * Complex.I) *
        Complex.exp (-((w : ℂ) * Complex.I) * (T₀ : ℂ)))).re = (w / 2) *
      (2 * (conj (P1 c ((w : ℂ) * Complex.I)) * Complex.I *
        (4 * ((w : ℂ) * Complex.I) ^ 3 + 3 * c.A₃ * ((w : ℂ) * Complex.I) ^ 2 +
          2 * c.A₂ * ((w : ℂ) * Complex.I) + c.A₁)).re -
        2 * (conj (P2 c L ((w : ℂ) * Complex.I)) * Complex.I *
          ((2 * c.B₂ * ((w : ℂ) * Complex.I) + c.B₁) * Rf L ((w : ℂ) * Complex.I) +
            Qp c ((w : ℂ) * Complex.I) *
              ((Complex.exp (-((w : ℂ) * Complex.I) * L) * L * (((w : ℂ) * Complex.I) * L) -
                (1 - Complex.exp (-((w : ℂ) * Complex.I) * L)) * L) /
                (((w : ℂ) * Complex.I) * L) ^ 2))).re) :=
    key_re_identity hPE hE1 hN rfl
  have hVfinal : (ζ'⁻¹).re = deriv (crossingFun c L) (w ^ 2) /
      (w ^ 2 * Complex.normSq (P1 c ((w : ℂ) * Complex.I))) := by
    rw [hVre, hX]
    have hY := deriv_crossingFun_eq c hL hw hKw0
    rw [hY]
  have hP1ne : P1 c ((w : ℂ) * Complex.I) ≠ 0 := by
    intro hcon
    rw [hcon, neg_zero] at hPE
    exact (mul_ne_zero hP₂ hE₀) hPE
  have hN1pos : 0 < Complex.normSq (P1 c ((w : ℂ) * Complex.I)) := by
    rw [← Complex.sq_norm]
    exact pow_pos (norm_pos_iff.mpr hP1ne) 2
  have hζsq : 0 < Complex.normSq ζ' := by
    rw [← Complex.sq_norm]
    exact pow_pos (norm_pos_iff.mpr hζ'ne) 2
  have hw2N : 0 < w ^ 2 * Complex.normSq (P1 c ((w : ℂ) * Complex.I)) :=
    mul_pos (pow_pos hw 2) hN1pos
  have hfin : ζ'.re = (ζ'⁻¹).re * Complex.normSq ζ' := by
    rw [Complex.inv_re, div_mul_cancel₀ _ (ne_of_gt hζsq)]
  constructor <;> intro hK
  · rw [hfin, hVfinal]
    exact mul_pos (div_pos hK hw2N) hζsq
  · rw [hfin, hVfinal]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hK hw2N) hζsq

end Domains.Biology.Epidemiology.MemoryDrivenSVQIReDerivRootSign
