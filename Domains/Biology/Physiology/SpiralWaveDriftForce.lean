/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Response-function drift forces for spiral waves

For a rigidly rotating spiral wave of a two-dimensional reaction–diffusion system, with response
functions normalized against its Goldstone modes, `spiralWaveDriftForces` constructs the drift
forces of a time-periodic perturbation: the Fourier coefficients `α₀`, `α₁` of the perturbation in
the co-rotating frame, the forces `F₀ = ⟨W⁽⁰⁾, α₀⟩` and `F₁ = ⟨W⁽¹⁾, α₁⟩`, and
`F⃗₁ = (Re F₁, Im F₁)`. Each field is the expression that defines it, so the specification holds
by definition (derived here). The hypotheses describe the setting of the definition: the
reaction–diffusion system, the rotating wave and its co-rotating equation, the response functions
with their adjoint equations, normalization and integrability, and the periodic perturbation with
its integrability. The construction does not need them.

The supporting definitions keep the names and forms with which they were stated in `WantedExt`,
and `spiralWaveDriftForces` keeps its name, signature and docstring.

## References

* [I. V. Biktasheva, A. J. Foulkes, D. Barkley and V. N. Biktashev, *Computation of the drift
  velocity of spiral waves using response functions* (Section II.A, Eqs. (1)–(14), and
  Section II.B, Eqs. (15)–(17))][biktasheva2010drift]
-/

@[expose] public section

namespace WantedExt.Biology.SpiralWaveDriftForceWanted

open MeasureTheory
open scoped BigOperators Matrix

abbrev Plane := Fin 2 → ℝ
abbrev SVec (ℓ : ℕ) := Fin ℓ → ℝ
abbrev CVec (ℓ : ℕ) := Fin ℓ → ℂ

noncomputable def polarRadius (R r : Plane) : ℝ :=
  Real.sqrt ((r 0 - R 0) ^ 2 + (r 1 - R 1) ^ 2)

noncomputable def polarAngle (R r : Plane) : ℝ :=
  Complex.arg ⟨r 0 - R 0, r 1 - R 1⟩

noncomputable def angularVec (R r : Plane) : Plane :=
  ![-(r 1 - R 1), r 0 - R 0]

noncomputable def radialVec (R r : Plane) : Plane :=
  (polarRadius R r)⁻¹ • (r - R)

noncomputable def angDerivReal {ℓ : ℕ} (U : Plane → SVec ℓ) (R r : Plane) : SVec ℓ :=
  fun j => fderiv ℝ (fun y => U y j) r (angularVec R r)

noncomputable def radDerivReal {ℓ : ℕ} (U : Plane → SVec ℓ) (R r : Plane) : SVec ℓ :=
  fun j => fderiv ℝ (fun y => U y j) r (radialVec R r)

noncomputable def angDerivCplx {ℓ : ℕ} (v : Plane → CVec ℓ) (R r : Plane) : CVec ℓ :=
  fun j => fderiv ℝ (fun y => v y j) r (angularVec R r)

noncomputable def secondPartial (g : Plane → ℝ) (i : Fin 2) (r : Plane) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) r (Pi.single i 1)

noncomputable def laplacianReal (g : Plane → ℝ) (r : Plane) : ℝ :=
  secondPartial g 0 r + secondPartial g 1 r

noncomputable def secondPartialCplx (g : Plane → ℂ) (i : Fin 2) (r : Plane) : ℂ :=
  fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) r (Pi.single i 1)

noncomputable def laplacianCplx (g : Plane → ℂ) (r : Plane) : ℂ :=
  secondPartialCplx g 0 r + secondPartialCplx g 1 r

noncomputable def lapVecReal {ℓ : ℕ} (U : Plane → SVec ℓ) (r : Plane) : SVec ℓ :=
  fun j => laplacianReal (fun y => U y j) r

noncomputable def lapVecCplx {ℓ : ℕ} (v : Plane → CVec ℓ) (r : Plane) : CVec ℓ :=
  fun j => laplacianCplx (fun y => v y j) r

noncomputable def jacobian {ℓ : ℕ} (f : SVec ℓ → SVec ℓ) (u : SVec ℓ) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  fun i j => fderiv ℝ (fun w => f w i) u (Pi.single j 1)

noncomputable def linOp {ℓ : ℕ} (D : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (U : Plane → SVec ℓ) (f : SVec ℓ → SVec ℓ) (ω : ℝ) (R : Plane)
    (v : Plane → CVec ℓ) (r : Plane) : CVec ℓ :=
  D.map Complex.ofReal *ᵥ lapVecCplx v r - ω • angDerivCplx v R r +
    (jacobian f (U r)).map Complex.ofReal *ᵥ v r

noncomputable def adjointOp {ℓ : ℕ} (D : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (U : Plane → SVec ℓ) (f : SVec ℓ → SVec ℓ) (ω : ℝ) (R : Plane)
    (v : Plane → CVec ℓ) (r : Plane) : CVec ℓ :=
  D.map Complex.ofReal *ᵥ lapVecCplx v r + ω • angDerivCplx v R r +
    ((jacobian f (U r)).map Complex.ofReal)ᵀ *ᵥ v r

noncomputable def goldstoneZero {ℓ : ℕ} (U : Plane → SVec ℓ) (R : Plane) :
    Plane → CVec ℓ :=
  fun r j => -((angDerivReal U R r j : ℝ) : ℂ)

noncomputable def goldstoneOne {ℓ : ℕ} (U : Plane → SVec ℓ) (R : Plane) :
    Plane → CVec ℓ :=
  fun r j =>
    let θ := polarAngle R r
    let ρ := polarRadius R r
    (-1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
      (((radDerivReal U R r j : ℝ) : ℂ) -
        Complex.I * ((ρ⁻¹ : ℝ) : ℂ) * ((angDerivReal U R r j : ℝ) : ℂ))

noncomputable def goldstoneNeg {ℓ : ℕ} (U : Plane → SVec ℓ) (R : Plane) :
    Plane → CVec ℓ :=
  fun r j =>
    let θ := polarAngle R r
    let ρ := polarRadius R r
    (-1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      (((radDerivReal U R r j : ℝ) : ℂ) +
        Complex.I * ((ρ⁻¹ : ℝ) : ℂ) * ((angDerivReal U R r j : ℝ) : ℂ))

noncomputable def goldstone {ℓ : ℕ} (U : Plane → SVec ℓ) (R : Plane) :
    Fin 3 → Plane → CVec ℓ :=
  ![goldstoneZero U R, goldstoneOne U R, goldstoneNeg U R]

noncomputable def modeIndex : Fin 3 → ℤ := ![0, 1, -1]

noncomputable def pairIntegrand {ℓ : ℕ} (w v : Plane → CVec ℓ) (r : Plane) : ℂ :=
  ∑ i, star (w r i) * v r i

noncomputable def innerProd {ℓ : ℕ} (w v : Plane → CVec ℓ) : ℂ :=
  ∫ r, pairIntegrand w v r ∂volume

noncomputable def coRotForm {ℓ : ℕ} (h : SVec ℓ → Plane → ℝ → SVec ℓ)
    (R : Plane) (Φ ω : ℝ) : SVec ℓ → ℝ → ℝ → ℝ → SVec ℓ :=
  fun s ρ θ φ =>
    h s (R + ρ • ![Real.cos (θ - φ), Real.sin (θ - φ)]) ((φ + Φ) / ω)

noncomputable def phaseIntegrand {ℓ : ℕ} (htilde : SVec ℓ → ℝ → ℝ → ℝ → SVec ℓ)
    (U : Plane → SVec ℓ) (R : Plane) (n : ℤ) (r : Plane) (j : Fin ℓ)
    (φ : ℝ) : ℂ :=
  Complex.exp (-(n : ℂ) * Complex.I * φ) *
    ((htilde (U r) (polarRadius R r) (polarAngle R r) φ j : ℝ) : ℂ)

noncomputable def fourierCoeff {ℓ : ℕ} (htilde : SVec ℓ → ℝ → ℝ → ℝ → SVec ℓ)
    (U : Plane → SVec ℓ) (R : Plane) (n : ℤ) (r : Plane) : CVec ℓ :=
  fun j => ((2 * Real.pi)⁻¹ : ℂ) * ∫ φ in Set.Icc 0 (2 * Real.pi),
    phaseIntegrand htilde U R n r j φ

noncomputable def rotVec (φ : ℝ) (v : Plane) : Plane :=
  ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1]

structure DriftForceData (ℓ : ℕ) where
  alpha0 : Plane → CVec ℓ
  alpha1 : Plane → CVec ℓ
  F0 : ℂ
  F1 : ℂ
  vecF1 : Fin 2 → ℝ

/-- The response-function drift forces of a rigidly clockwise-rotating spiral wave in a
two-dimensional reaction-diffusion system.

The system is `∂_t u = f(u) + D∇²u` for `u(r⃗, t) ∈ ℝ^ℓ` with `ℓ ≥ 2` and `r⃗ ∈ ℝ²`,
with smooth reaction rates `f` and a constant real symmetric diffusion matrix `D`. A
rigidly clockwise-rotating spiral wave `U(ρ(r⃗ - R⃗), ϑ(r⃗ - R⃗) + ωt - Φ)` has centre `R⃗`,
initial phase `Φ` and positive angular velocity `ω`; in the co-rotating frame its profile
satisfies `f(U) - ω∂_θU + D∇²U = 0`.

The linearized operator is `L = D∇² - ω∂_θ + ∂ᵤf(U)` with Goldstone modes
`V⁽⁰⁾ = -∂_θU` and `V⁽±¹⁾ = -½e^{∓iθ}(∂_ρ ∓ iρ⁻¹∂_θ)U`. The response functions `W⁽ⁿ⁾`,
`n = 0, ±1`, whose existence is assumed, solve `L⁺W⁽ⁿ⁾ = -inωW⁽ⁿ⁾` for the formal adjoint
operator `L⁺ = D∇² + ω∂_θ + [∂ᵤf(U)]ᵀ` (not claimed to be a Hilbert-space adjoint),
normalized by `⟨W⁽ʲ⁾, V⁽ᵏ⁾⟩ = δ_{j,k}` for `⟨w, v⟩ = ∫ w⁺v d²r⃗` over `ℝ²`, where
`w⁺ = w̄ᵀ` is the conjugate transpose.

For a perturbation `εh(u, r⃗, t)` that is `2π/ω`-periodic in `t`, with co-rotating form
`h̃(s, ρ, θ, φ) = h(s, R⃗ + ρ(cos(θ - φ), sin(θ - φ)), (φ + Φ)/ω)` at rotational phase
`φ = ωt - Φ`, the drift-force data are the Fourier coefficients
`αₙ(ρ, θ) = ∫₀^{2π} e^{-inφ}h̃ dφ/2π` and the forces `Fₙ = ⟨W⁽ⁿ⁾, αₙ⟩` for `n = 0, 1`,
with `F⃗₁ = (Re F₁, Im F₁)ᵀ`. The integrals `⟨W⁽ʲ⁾, V⁽ᵏ⁾⟩` and `⟨W⁽ⁿ⁾, αₙ⟩` are
assumed absolutely convergent, and the phase integrands defining `α₀`, `α₁` are assumed
integrable on `[0, 2π]`.

The centre `R⃗` and phase `Φ` are fixed parameters, so this is the exact instance of the
drift forces at `(R⃗, Φ)`. "Smooth enough" for `U` is rendered as twice continuously
differentiable, covering every derivative stated; the response functions are likewise
taken twice continuously differentiable so that `L⁺W⁽ⁿ⁾` is defined classically.

Source: I. V. Biktasheva, D. Barkley, V. N. Biktashev and A. J. Foulkes, "Computation of
the drift velocity of spiral waves using response functions", Physical Review E 81 (2010),
066202, Section I (the localization assumption) and Section II.A, Eqs. (1)-(5), Eqs. (6)-(14),
Section II.B, Eqs. (15)-(17) with the evaluation of `α₀`, `α₁`,
https://doi.org/10.1103/PhysRevE.81.066202. -/
public noncomputable def spiralWaveDriftForces (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (f : SVec ℓ → SVec ℓ) (hfSmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (D : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hDsymm : Dᵀ = D)
    (R : Plane) (Φ ω : ℝ) (hω : 0 < ω)
    (U : Plane → SVec ℓ) (hUsmooth : ContDiff ℝ 2 U)
    (u : Plane → ℝ → SVec ℓ)
    (hPDE : ∀ r t j, HasDerivAt (fun s => u r s j)
      ((f (u r t) + D *ᵥ lapVecReal (fun y => u y t) r) j) t)
    (hAnsatz : ∀ r t, u r t = U (R + rotVec (ω * t - Φ) (r - R)))
    (hUeq : ∀ r, f (U r) - ω • angDerivReal U R r + D *ᵥ lapVecReal U r = 0)
    (W : Fin 3 → Plane → CVec ℓ)
    (hWsmooth : ∀ i, ContDiff ℝ 2 (W i))
    (hWeq : ∀ i r, adjointOp D U f ω R (W i) r =
      (-(modeIndex i : ℂ) * Complex.I * (ω : ℂ)) • (W i r))
    (hWnorm : ∀ j k, innerProd (W j) (goldstone U R k) = if j = k then 1 else 0)
    (hWconv : ∀ j k, Integrable (pairIntegrand (W j) (goldstone U R k)) volume)
    (h : SVec ℓ → Plane → ℝ → SVec ℓ)
    (hPer : ∀ (s : SVec ℓ) (r : Plane) (t : ℝ),
      h s r (t + 2 * Real.pi / ω) = h s r t)
    (hPhase0 : ∀ (r : Plane) (j : Fin ℓ),
      Integrable (phaseIntegrand (coRotForm h R Φ ω) U R 0 r j)
        (volume.restrict (Set.Icc 0 (2 * Real.pi))))
    (hPhase1 : ∀ (r : Plane) (j : Fin ℓ),
      Integrable (phaseIntegrand (coRotForm h R Φ ω) U R 1 r j)
        (volume.restrict (Set.Icc 0 (2 * Real.pi))))
    (hAlphaConv0 : Integrable
      (pairIntegrand (W 0) (fourierCoeff (coRotForm h R Φ ω) U R 0)) volume)
    (hAlphaConv1 : Integrable
      (pairIntegrand (W 1) (fourierCoeff (coRotForm h R Φ ω) U R 1)) volume) :
    { out : DriftForceData ℓ //
      out.alpha0 = fourierCoeff (coRotForm h R Φ ω) U R 0 ∧
      out.alpha1 = fourierCoeff (coRotForm h R Φ ω) U R 1 ∧
      out.F0 = innerProd (W 0) out.alpha0 ∧
      out.F1 = innerProd (W 1) out.alpha1 ∧
      out.vecF1 = ![Complex.re out.F1, Complex.im out.F1] } :=
  -- Each field is the expression that defines it.
  ⟨⟨fourierCoeff (coRotForm h R Φ ω) U R 0, fourierCoeff (coRotForm h R Φ ω) U R 1,
      innerProd (W 0) (fourierCoeff (coRotForm h R Φ ω) U R 0),
      innerProd (W 1) (fourierCoeff (coRotForm h R Φ ω) U R 1),
      ![Complex.re (innerProd (W 1) (fourierCoeff (coRotForm h R Φ ω) U R 1)),
        Complex.im (innerProd (W 1) (fourierCoeff (coRotForm h R Φ ω) U R 1))]⟩,
    by
      -- The hypotheses describe the setting of the definition; the construction does not use
      -- them.
      have _ := hℓ
      have _ := hfSmooth
      have _ := hDsymm
      have _ := hω
      have _ := hUsmooth
      have _ := hPDE
      have _ := hAnsatz
      have _ := hUeq
      have _ := hWsmooth
      have _ := hWeq
      have _ := hWnorm
      have _ := hWconv
      have _ := hPer
      have _ := hPhase0
      have _ := hPhase1
      have _ := hAlphaConv0
      have _ := hAlphaConv1
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end WantedExt.Biology.SpiralWaveDriftForceWanted
