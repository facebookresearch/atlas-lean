/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import MathlibExt.Analysis.Fourier.ConvolutionTheorem

@[expose] public noncomputable section

namespace MathlibExt.Analysis.FreeSchrodingerPropagatorWanted

open MeasureTheory FourierTransform
open scoped SchwartzMap

noncomputable def freeSchrodingerPropagator (d : ℕ) (t : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) =>
    Complex.exp (((-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I))

/-- **Free Schrödinger propagator and dispersive decay.** For `d ≥ 1`, the Schwartz-space
propagator `U(t) = e^{itΔ}`, defined by the Fourier multiplier
`exp(-4π² i t |ξ|²)`, solves `i ∂ₜu + Δu = 0` with initial value `u₀` and extends to a strongly
continuous one-parameter group of complex linear unitary operators on `L²(ℝᵈ)`.
For nonzero time the evolved value `(U(t)u₀)(x)` is
`(4π|t|)^(-d/2) exp(-i π d sgn(t)/4) ∫ exp(i |x-y|²/(4t)) u₀(y) dy`,
which specifies the principal branch of `(4π i t)^(-d/2)`.
The essential `L∞` norm of `U(t)u₀` is at most `(4π|t|)^(-d/2) ‖u₀‖₁`, and for conjugate exponents
`2 ≤ p ≤ ∞` it satisfies `‖U(t)u₀‖ₚ ≤ C(d,p) |t|^(-d(1/2-1/p)) ‖u₀‖ₚ′`.
The integral representation and exact dispersive estimate are stated for Schwartz initial data.
For each nonzero time and each conjugate pair, the interpolated operator extends to a bounded
complex linear map from `Lᵖ′` to `Lᵖ` agreeing with the Schwartz propagator.
Lebesgue measure is used throughout; strong continuity means continuity of every `L²` orbit.
The reciprocal exponent is
`(p⁻¹).toReal`, equal to zero at `p = ∞`, and the positive interpolation constant is
independent of time and initial data.

Source: T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*,
AMS CBMS 106 (2006), §2.2, (2.11)–(2.14), https://doi.org/10.1090/cbms/106.
-/
theorem_wanted free_schrodinger_propagator_unitary_dispersive (d : ℕ) (hd : 1 ≤ d) :
    (∀ (t : ℝ) (u₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (ξ : EuclideanSpace ℝ (Fin d)),
      𝓕 (freeSchrodingerPropagator d t u₀) ξ =
        Complex.exp (((-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) *
          𝓕 u₀ ξ) ∧
    (∀ (u₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      freeSchrodingerPropagator d 0 u₀ = u₀) ∧
    (∀ (u₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      ∃ v : ℂ, HasDerivAt (fun s : ℝ => freeSchrodingerPropagator d s u₀ x) v t ∧
        Complex.I * v + (Laplacian.laplacian (freeSchrodingerPropagator d t u₀)) x = 0) ∧
    (∃ U : ℝ →
        (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      (∀ f, U 0 f = f) ∧
      (∀ (s t : ℝ) f, U (s + t) f = U s (U t f)) ∧
      (∀ f, Continuous (fun t : ℝ => U t f)) ∧
      (∀ (t : ℝ) (u₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        U t (u₀.toLp 2) = (freeSchrodingerPropagator d t u₀).toLp 2)) ∧
    (∀ (t : ℝ), t ≠ 0 → ∀ (u₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (x : EuclideanSpace ℝ (Fin d)),
      freeSchrodingerPropagator d t u₀ x =
        ((Real.rpow (4 * Real.pi * |t|) (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (((-Real.pi * (d : ℝ) / 4 * Real.sign t : ℝ) : ℂ) * Complex.I) *
          ∫ y : EuclideanSpace ℝ (Fin d),
            Complex.exp (((‖x - y‖ ^ 2 / (4 * t) : ℝ) : ℂ) * Complex.I) * u₀ y) ∧
    (∀ (t : ℝ), t ≠ 0 → ∀ (u₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ‖(freeSchrodingerPropagator d t u₀).toLp ⊤‖ ≤
        Real.rpow (4 * Real.pi * |t|) (-(d : ℝ) / 2) * ‖u₀.toLp 1‖) ∧
    (∀ (p p' : ENNReal) (hp : 2 ≤ p) (hconj : ENNReal.HolderConjugate p p'),
      letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp⟩
      letI : Fact (1 ≤ p') := ⟨hconj.symm.one_le⟩
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), t ≠ 0 →
        ∃ V : Lp ℂ p' (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
            Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
          (∀ (u₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
            V (u₀.toLp p') = (freeSchrodingerPropagator d t u₀).toLp p) ∧
          ∀ f, ‖V f‖ ≤
            C * Real.rpow |t| (-(d : ℝ) * (1 / 2 - (p⁻¹).toReal)) * ‖f‖)

end MathlibExt.Analysis.FreeSchrodingerPropagatorWanted
