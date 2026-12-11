/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/a/Schwartz/Basic.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and `SpherePacking.ForMathlib` into
`MathlibExt`; adapted to dimension 24 and weight -8 (the kernel `φ` of Cohn,
Kumar, Miller, Radchenko and Viazovska in place of Viazovska's `φ₀`); split the source file into
several files; adapted the proofs to the current Mathlib API and replaced helpers by Mathlib or
ATLAS declarations.
-/

module

public import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
public import MathlibExt.Geometry.SpherePacking.MagicFunction.IntegralParametrisations
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Expansions
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# The contour integrals defining the `+1` Fourier eigenfunction in dimension 24

Cohn, Kumar, Miller, Radchenko and Viazovska define the `+1` eigenfunction `a` of the
24-dimensional magic function, for `u = ‖x‖² = r²`, by [CKMRV, (2.6)]

`a(u) = ∫_{-1}^{i} φ(-1/(z+1)) (z+1)¹⁰ e^{πiuz} dz + ∫_{1}^{i} φ(-1/(z-1)) (z-1)¹⁰ e^{πiuz} dz`
`     - 2 ∫_{0}^{i} φ(-1/z) z¹⁰ e^{πiuz} dz + 2 ∫_{i}^{i∞} φ(z) e^{πiuz} dz`,

where `φ = φ₂₄` is the weight `-8` quasimodular kernel of [CKMRV, (2.1)]. We split the first two
contours at `-1 + i` and `1 + i`, giving six pieces `I₂₄₁'`, ..., `I₂₄₆'` along the
parametrisations `z₁'`, ..., `z₆'`, exactly as in the 8-dimensional construction.

## Main definitions

* `a.ComplexIntegrands.Φ₁'`, ..., `Φ₆'`: the complex integrands.
* `I₂₄₁'`, ..., `I₂₄₆'`: the six scalar contour integrals.
* `a₂₄'`: their sum, the radial profile of `a` in the variable `u = ‖x‖²`.

## Main statements

* `I₂₄₁'_eq`, ..., `I₂₄₆'_eq`: explicit real-variable formulas for the six pieces.
* `φ₂₄''_holo`: `φ₂₄''` is holomorphic on the upper half-plane.
* `φ₂₄''_add_one`: `φ₂₄''` is `1`-periodic on the upper half-plane.
* `exists_pos_norm_φ₂₄''_le`: `‖φ₂₄'' z‖ ≤ C e^{-2π Im z}` for `Im z > 1/2`, with `C > 0`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped UpperHalfPlane
open Set Complex Real MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

noncomputable section

/-! ### Properties of the kernel `φ₂₄''` -/

/-- `φ₂₄''` is holomorphic on the upper half-plane. -/
public theorem φ₂₄''_holo : DifferentiableOn ℂ φ₂₄'' UpperHalfPlane.upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp φ₂₄_mdifferentiable).congr fun z hz => by
    have hz' : 0 < z.im := hz
    simp [φ₂₄'', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- `φ₂₄''` is `1`-periodic on the upper half-plane: `φ₂₄'' (z + 1) = φ₂₄'' z` for `Im z > 0`. -/
public theorem φ₂₄''_add_one (z : ℂ) (hz : 0 < z.im) : φ₂₄'' (z + 1) = φ₂₄'' z := by
  have h1 : 0 < (z + 1).im := by simpa using hz
  have hv : (⟨z + 1, h1⟩ : ℍ) = (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) := by
    ext
    simp [add_comm]
  have e1 : φ₂₄'' (z + 1) = φ₂₄ ⟨z + 1, h1⟩ := φ₂₄''_coe ⟨z + 1, h1⟩
  have e2 : φ₂₄'' z = φ₂₄ ⟨z, hz⟩ := φ₂₄''_coe ⟨z, hz⟩
  rw [e1, e2, hv, φ₂₄_periodic]

/-- The decay `‖φ₂₄'' z‖ ≤ C₀ e^{-2π Im z}` of [CKMRV, (2.1)] on `Im z > 1/2`, with a positive
constant `C₀` (see `norm_φ₂₄''_le`). -/
public theorem exists_pos_norm_φ₂₄''_le :
    ∃ C₀ > 0, ∀ z : ℂ, 1 / 2 < z.im → ‖φ₂₄'' z‖ ≤ C₀ * rexp (-2 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄''_le
  refine ⟨max C 1, by positivity, fun z hz => (hC z hz).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-- A bound `‖φ₂₄'' z‖ ≤ C₀ e^{-2π Im z}` on `Im z > 1/2` gives `‖φ₂₄'' z‖ ≤ C₀ e^{-π}` there. -/
public theorem norm_φ₂₄''_le_mul_exp_neg_pi {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h : ∀ z : ℂ, 1 / 2 < z.im → ‖φ₂₄'' z‖ ≤ C₀ * rexp (-2 * π * z.im)) {z : ℂ}
    (hz : 1 / 2 < z.im) : ‖φ₂₄'' z‖ ≤ C₀ * rexp (-π) := by
  refine (h z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀)
  nlinarith [Real.pi_pos]

/-- `I ^ 10 = -1`. -/
public lemma I_pow_ten : (I : ℂ) ^ 10 = -1 := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, pow_mul, I_sq]
  norm_num

variable (r : ℝ)

namespace a.ComplexIntegrands

/-- The integrand `z ↦ φ₂₄'' (-1 / (z + 1)) * (z + 1) ^ 10 * exp (π i r z)` of `I₂₄₁'` and
`I₂₄₂'` [CKMRV, (2.6)]. -/
@[expose] public def Φ₁' : ℂ → ℂ :=
  fun z ↦ φ₂₄'' (-1 / (z + 1)) * (z + 1) ^ 10 * cexp (π * I * r * (z : ℂ))
/-- `Φ₂' r` is `Φ₁' r`; the copy keeps the indexing of the six contour pieces uniform. -/
@[expose] public def Φ₂' : ℂ → ℂ := Φ₁' r
/-- The integrand `z ↦ φ₂₄'' (-1 / (z - 1)) * (z - 1) ^ 10 * exp (π i r z)` of `I₂₄₃'` and
`I₂₄₄'` [CKMRV, (2.6)]. -/
@[expose] public def Φ₃' : ℂ → ℂ :=
  fun z ↦ φ₂₄'' (-1 / (z - 1)) * (z - 1) ^ 10 * cexp (π * I * r * (z : ℂ))
/-- `Φ₄' r` is `Φ₃' r`; the copy keeps the indexing of the six contour pieces uniform. -/
@[expose] public def Φ₄' : ℂ → ℂ := Φ₃' r
/-- The integrand `z ↦ φ₂₄'' (-1 / z) * z ^ 10 * exp (π i r z)` of `I₂₄₅'` [CKMRV, (2.6)]. -/
@[expose] public def Φ₅' : ℂ → ℂ :=
  fun z ↦ φ₂₄'' (-1 / z) * z ^ 10 * cexp (π * I * r * (z : ℂ))
/-- The integrand `z ↦ φ₂₄'' z * exp (π i r z)` of `I₂₄₆'` [CKMRV, (2.6)]. -/
@[expose] public def Φ₆' : ℂ → ℂ := fun z ↦ φ₂₄'' z * cexp (π * I * r * (z : ℂ))

end a.ComplexIntegrands

namespace a.RealIntegrands

open a.ComplexIntegrands

/-- The real integrand `t ↦ I * Φ₁' r (z₁' t)` along the contour piece `z₁'`. -/
@[expose] public def Φ₁ : ℝ → ℂ := fun t ↦ I * Φ₁' r (z₁' t)
/-- The real integrand `t ↦ Φ₂' r (z₂' t)` along the contour piece `z₂'`. -/
@[expose] public def Φ₂ : ℝ → ℂ := fun t ↦ Φ₂' r (z₂' t)
/-- The real integrand `t ↦ I * Φ₃' r (z₃' t)` along the contour piece `z₃'`. -/
@[expose] public def Φ₃ : ℝ → ℂ := fun t ↦ I * Φ₃' r (z₃' t)
/-- The real integrand `t ↦ -1 * Φ₄' r (z₄' t)` along the contour piece `z₄'`. -/
@[expose] public def Φ₄ : ℝ → ℂ := fun t ↦ -1 * Φ₄' r (z₄' t)
/-- The real integrand `t ↦ I * Φ₅' r (z₅' t)` along the contour piece `z₅'`. -/
@[expose] public def Φ₅ : ℝ → ℂ := fun t ↦ I * Φ₅' r (z₅' t)
/-- The real integrand `t ↦ I * Φ₆' r (z₆' t)` along the contour piece `z₆'`. -/
@[expose] public def Φ₆ : ℝ → ℂ := fun t ↦ I * Φ₆' r (z₆' t)

/-- Unfolding lemma: `Φ₁ r = fun t ↦ I * Φ₁' r (z₁' t)`. -/
@[simp] public lemma Φ₁_def : Φ₁ r = fun t ↦ I * Φ₁' r (z₁' t) := rfl
/-- Unfolding lemma: `Φ₂ r = fun t ↦ Φ₂' r (z₂' t)`. -/
@[simp] public lemma Φ₂_def : Φ₂ r = fun t ↦ Φ₂' r (z₂' t) := rfl
/-- Unfolding lemma: `Φ₃ r = fun t ↦ I * Φ₃' r (z₃' t)`. -/
@[simp] public lemma Φ₃_def : Φ₃ r = fun t ↦ I * Φ₃' r (z₃' t) := rfl
/-- Unfolding lemma: `Φ₄ r = fun t ↦ -1 * Φ₄' r (z₄' t)`. -/
@[simp] public lemma Φ₄_def : Φ₄ r = fun t ↦ -1 * Φ₄' r (z₄' t) := rfl
/-- Unfolding lemma: `Φ₆ r = fun t ↦ I * Φ₆' r (z₆' t)`. -/
@[simp] public lemma Φ₆_def : Φ₆ r = fun t ↦ I * Φ₆' r (z₆' t) := rfl

end a.RealIntegrands

open a.RealIntegrands

/-- The contour piece `I₂₄₁' u = ∫ t in 0..1, i Φ₁'(z₁' t)` of [CKMRV, (2.6)], along the segment
from `-1` to `-1 + i`. -/
@[expose] public def I₂₄₁' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₁ x t
/-- The contour piece `I₂₄₂' u = ∫ t in 0..1, Φ₁'(z₂' t)` of [CKMRV, (2.6)], along the segment
from `-1 + i` to `i`. -/
@[expose] public def I₂₄₂' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₂ x t
/-- The contour piece `I₂₄₃' u = ∫ t in 0..1, i Φ₃'(z₃' t)` of [CKMRV, (2.6)], along the segment
from `1` to `1 + i`. -/
@[expose] public def I₂₄₃' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₃ x t
/-- The contour piece `I₂₄₄' u = ∫ t in 0..1, -Φ₃'(z₄' t)` of [CKMRV, (2.6)], along the segment
from `1 + i` to `i`. -/
@[expose] public def I₂₄₄' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₄ x t
/-- The contour piece `I₂₄₅' u = -2 ∫ t in 0..1, i Φ₅'(z₅' t)` of [CKMRV, (2.6)], along the
segment from `0` to `i`. -/
@[expose] public def I₂₄₅' : ℝ → ℂ := fun x ↦ -2 * ∫ t in (0 : ℝ)..1, Φ₅ x t
/-- The contour piece `I₂₄₆' u = 2 ∫ t ≥ 1, i Φ₆'(z₆' t)` of [CKMRV, (2.6)], along the ray from
`i` to `i∞`. -/
@[expose] public def I₂₄₆' : ℝ → ℂ := fun x ↦ 2 * ∫ t in Ici (1 : ℝ), Φ₆ x t

/-- The radial profile `a₂₄' u = I₂₄₁' u + ⋯ + I₂₄₆' u` of the `+1` Fourier eigenfunction of
[CKMRV, (2.6)], in the variable `u = ‖x‖²`. -/
@[expose] public def a₂₄' : ℝ → ℂ :=
  fun x ↦ I₂₄₁' x + I₂₄₂' x + I₂₄₃' x + I₂₄₄' x + I₂₄₅' x + I₂₄₆' x

open intervalIntegral
open a.ComplexIntegrands

/-- Explicit form of `I₂₄₁'`:
`I₂₄₁' r = ∫ t in 0..1, -i φ(-1/(it)) t¹⁰ e^{-πir} e^{-πrt}`. -/
public lemma I₂₄₁'_eq (r : ℝ) : I₂₄₁' r = ∫ t in (0 : ℝ)..1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * I * r) * cexp (-π * r * t) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₁, Φ₁', z₁'_eq_of_mem ht, show ((-1 : ℂ) + I * t + 1) = I * t by ring, mul_pow,
    I_pow_ten, show ((π : ℂ) * I * r * (-1 + I * t)) = -π * I * r + -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- `I₂₄₁'` as an integral over `Ioc 0 1`. -/
public lemma I₂₄₁'_eq_Ioc (r : ℝ) : I₂₄₁' r = ∫ (t : ℝ) in Ioc 0 1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * I * r) * cexp (-π * r * t) := by
  simp [I₂₄₁'_eq, intervalIntegral.integral_of_le zero_le_one]

/-- Explicit form of `I₂₄₂'`:
`I₂₄₂' r = ∫ t in 0..1, φ(-1/(t+i)) (t+i)¹⁰ e^{-πir} e^{πirt} e^{-πr}`. -/
public lemma I₂₄₂'_eq (r : ℝ) : I₂₄₂' r = ∫ t in (0 : ℝ)..1, φ₂₄'' (-1 / (t + I))
    * (t + I) ^ 10 * cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₂, Φ₂', Φ₁', z₂'_eq_of_mem ht, show (-1 + (t : ℂ) + I + 1) = t + I from by ring,
    show ((π : ℂ) * I * r * (-1 + t + I)) = -π * I * r + π * I * r * t + -π * r by
      linear_combination ↑π * r * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- Explicit form of `I₂₄₃'`:
`I₂₄₃' r = ∫ t in 0..1, -i φ(-1/(it)) t¹⁰ e^{πir} e^{-πrt}`. -/
public lemma I₂₄₃'_eq (r : ℝ) : I₂₄₃' r = ∫ t in (0 : ℝ)..1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (π * I * r) * cexp (-π * r * t) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₃, Φ₃', z₃'_eq_of_mem ht, show (1 + I * (t : ℂ) - 1) = I * t from by ring, mul_pow,
    I_pow_ten, show ((π : ℂ) * I * r * (1 + I * t)) = π * I * r + -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- Explicit form of `I₂₄₄'`:
`I₂₄₄' r = ∫ t in 0..1, -φ(-1/(-t+i)) (-t+i)¹⁰ e^{πir} e^{-πirt} e^{-πr}`. -/
public lemma I₂₄₄'_eq (r : ℝ) : I₂₄₄' r = ∫ t in (0 : ℝ)..1, -1 * φ₂₄'' (-1 / (-t + I))
    * (-t + I) ^ 10 * cexp (π * I * r) * cexp (-π * I * r * t) * cexp (-π * r) := by
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Φ₄, Φ₄', Φ₃', z₄'_eq_of_mem ht, show ((1 : ℂ) - t + I - 1) = -t + I from by ring,
    show ((π : ℂ) * I * r * (1 - t + I)) = π * I * r + -π * I * r * t + -π * r by
      linear_combination ↑π * r * (I_sq : (I : ℂ) ^ 2 = -1), Complex.exp_add]; ring

/-- Explicit form of `I₂₄₅'`: `I₂₄₅' r = -2 ∫ t in 0..1, -i φ(-1/(it)) t¹⁰ e^{-πrt}`. -/
public lemma I₂₄₅'_eq (r : ℝ) : I₂₄₅' r = -2 * ∫ t in (0 : ℝ)..1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * r * t) := by
  simp only [I₂₄₅', Φ₅, Φ₅']; congr 1
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [z₅'_eq_of_mem ht, mul_pow, I_pow_ten, show ((π : ℂ) * I * r * (I * t)) = -π * r * t by
    linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1)]; ring

/-- `I₂₄₅'` as an integral over `Ioc 0 1`. -/
public lemma I₂₄₅'_eq_Ioc (r : ℝ) : I₂₄₅' r = -2 * ∫ (t : ℝ) in Ioc 0 1, -I
    * φ₂₄'' (-1 / (I * t)) * t ^ 10 * cexp (-π * r * t) := by
  simp [I₂₄₅'_eq, intervalIntegral.integral_of_le zero_le_one]

/-- Explicit form of `I₂₄₆'`: `I₂₄₆' r = 2 ∫ t ≥ 1, i φ(it) e^{-πrt}`. -/
public lemma I₂₄₆'_eq (r : ℝ) : I₂₄₆' r = 2 * ∫ t in Ici (1 : ℝ), I
    * φ₂₄'' (I * t) * cexp (-π * r * t) := by
  simp only [I₂₄₆', Φ₆, Φ₆']; congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
  rw [z₆'_eq_of_mem ht, show ((π : ℂ) * I * r * (I * t)) = -π * r * t by
      linear_combination ↑π * r * t * (I_sq : (I : ℂ) ^ 2 = -1)]; ring

end

/-! ### Holomorphy and smoothness of the integrands -/

open scoped Function Manifold ContDiff
open a.ComplexIntegrands a.RealIntegrands UpperHalfPlane

local notation "ℍ₀" => upperHalfPlaneSet
local notation "Holo(" f ")" => DifferentiableOn ℂ f ℍ₀

namespace a.ComplexIntegrands

variable {r : ℝ}

private lemma mapsTo_smulAux' (g : GL (Fin 2) ℝ) :
    MapsTo (UpperHalfPlane.smulAux' g) ℍ₀ ℍ₀ := fun z hz => by
  simpa [upperHalfPlaneSet, UpperHalfPlane.smulAux] using
    (UpperHalfPlane.smulAux g ⟨z, by simpa [upperHalfPlaneSet] using hz⟩).2

/-- The integrand `Φ₁' r` is holomorphic on `upperHalfPlaneSet`. -/
public theorem Φ₁'_holo : Holo(Φ₁' r) := by
  refine DifferentiableOn.mul ?_ (by fun_prop)
  refine DifferentiableOn.mul ?_ <| (differentiable_fun_id.differentiableOn.add_const 1).pow 10
  refine φ₂₄''_holo.comp ((differentiableOn_const (-1)).div (differentiableOn_id.add_const 1)
    fun z hz h0 => (ne_of_gt hz) (by simpa using congrArg Complex.im h0)) ?_
  let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, 1]) (!![1, 1; -1, 0])
    (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
  exact MapsTo.congr (mapsTo_smulAux' g) fun _ _ ↦ by simp [smulAux', g, num, denom, σ]

/-- The integrand `Φ₁' r` is smooth as a complex function on `upperHalfPlaneSet`. -/
public theorem Φ₁'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₁' r) ℍ₀ :=
  Φ₁'_holo.contDiffOn isOpen_upperHalfPlaneSet

/-- The integrand `Φ₃' r` is holomorphic on `upperHalfPlaneSet`. -/
public theorem Φ₃'_holo : Holo(Φ₃' r) := by
  refine DifferentiableOn.mul ?_ (by fun_prop)
  refine DifferentiableOn.mul ?_ <| (differentiable_fun_id.differentiableOn.sub_const 1).pow 10
  refine φ₂₄''_holo.comp ((differentiableOn_const (-1)).div (differentiableOn_id.sub_const 1)
    fun z hz h0 => (ne_of_gt hz) (by simpa using congrArg Complex.im h0)) ?_
  let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, -1]) (!![-1, 1; -1, 0])
    (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
  exact MapsTo.congr (mapsTo_smulAux' g) fun _ _ ↦ by
    simp [smulAux', g, num, denom, σ, ← sub_eq_add_neg]

/-- The integrand `Φ₃' r` is smooth as a complex function on `upperHalfPlaneSet`. -/
public theorem Φ₃'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₃' r) ℍ₀ :=
  Φ₃'_holo.contDiffOn isOpen_upperHalfPlaneSet

/-- The integrand `Φ₃' r` is smooth as a real function on `upperHalfPlaneSet`. -/
public theorem Φ₃'_contDiffOn : ContDiffOn ℝ ∞ (Φ₃' r) ℍ₀ :=
  ((Φ₃'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ

/-- The integrand `Φ₆' r` is smooth as a complex function on `upperHalfPlaneSet`. -/
public theorem Φ₆'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₆' r) ℍ₀ :=
  (((φ₂₄''_holo.mul (by fun_prop : DifferentiableOn ℂ
      (fun z : ℂ => cexp (π * (Complex.I : ℂ) * r * z)) ℍ₀)).congr fun _ _ => rfl :
    Holo(Φ₆' r))).contDiffOn isOpen_upperHalfPlaneSet

end a.ComplexIntegrands

namespace a.RealIntegrands

variable {r : ℝ}

/-- Smoothness of the real integrand `Φ₂ r` on `Icc (0, 1)`. -/
public theorem Φ₂_contDiffOn : ContDiffOn ℝ ∞ (Φ₂ r) (Icc (0 : ℝ) 1) := by
  simpa [Φ₂_def, Φ₂', Function.comp_def] using
    (((Φ₁'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ).comp
    (((contDiffOn_const.add ofRealCLM.contDiff.contDiffOn).add contDiffOn_const).congr
      fun y hy ↦ by simpa [add_assoc] using z₂'_eq_of_mem (t := y) hy) z₂'_mapsto

/-- Smoothness of the real integrand `Φ₄ r` on `Icc (0, 1)`. -/
public theorem Φ₄_contDiffOn : ContDiffOn ℝ ∞ (Φ₄ r) (Icc (0 : ℝ) 1) := by
  simpa [Φ₄_def, Φ₄', smul_eq_mul] using ContDiffOn.const_smul (c := (-1 : ℂ))
    ((Φ₃'_contDiffOn (r := r)).comp
      (((contDiffOn_const.sub ofRealCLM.contDiff.contDiffOn).add contDiffOn_const).congr
        fun y hy ↦ by simpa [sub_eq_add_neg, add_assoc] using z₄'_eq_of_mem (t := y) hy)
      z₄'_mapsto)

/-- Smoothness of the real integrand `Φ₆ r` on `Ici 1`. -/
public theorem Φ₆_contDiffOn : ContDiffOn ℝ ∞ (Φ₆ r) (Ici (1 : ℝ)) := by
  simpa [Φ₆_def, smul_eq_mul] using ContDiffOn.const_smul (c := Complex.I)
    ((((Φ₆'_contDiffOn_ℂ (r := r))).restrict_scalars ℝ).comp
      ((contDiffOn_const.mul ofRealCLM.contDiff.contDiffOn).congr
        fun y hy ↦ by simpa using z₆'_eq_of_mem (t := y) hy)
      z₆'_mapsto)

end a.RealIntegrands

end MathlibExt.Geometry.SpherePacking.Dim24
