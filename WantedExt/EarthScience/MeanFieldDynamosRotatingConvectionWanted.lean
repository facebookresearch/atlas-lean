/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mean-field dynamos and rotating convection

Formal target statements for five results on turbulent, rotating, electrically conducting
fluids:

1. The Steenbeck–Krause–Rädler mean-field alpha effect and the alpha-squared dynamo.
2. Taylor's constraint for magnetostrophic dynamos.
3. Busse's columnar convection onset in a rapidly rotating sphere.
4. Chandrasekhar's onset theorems for rotating and hydromagnetic convection.
5. The Howard–Busse and Doering–Constantin Nusselt-number upper bound.

Space is modeled as `Fin 3 → ℝ`, with Euclidean quantities written out through
coordinates. Linear normal modes are complex fields `ℝ³ → ℂ` or `ℝ³ → ℂ³`; derivatives are
real Fréchet derivatives, so the same operators act on real and complex fields.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.MeanFieldDynamosRotatingConvectionWanted

noncomputable section

/-- Points and vectors of Euclidean space `ℝ³`, as coordinate triples `Fin 3 → ℝ`. -/
abbrev R3 : Type := Fin 3 → ℝ

/-- Euclidean squared length `|x|² = x₀² + x₁² + x₂²`. -/
def normSq (x : R3) : ℝ := ∑ i : Fin 3, x i ^ 2

/-- Euclidean length `|x| = √(x₀² + x₁² + x₂²)`. -/
def eNorm (x : R3) : ℝ := Real.sqrt (normSq x)

/-- Bilinear dot product `u · v = u₀ v₀ + u₁ v₁ + u₂ v₂` (no complex conjugation). -/
def dotK {K : Type*} [CommRing K] (u v : Fin 3 → K) : K := ∑ i : Fin 3, u i * v i

/-- Cross product `u × v = (u₁ v₂ - u₂ v₁, u₂ v₀ - u₀ v₂, u₀ v₁ - u₁ v₀)`. -/
def cross {K : Type*} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Partial derivative `∂ⱼ f(x) = Df(x) eⱼ` along the `j`-th coordinate vector `eⱼ`
(componentwise for vector-valued `f`). -/
def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (j : Fin 3) (x : R3) : E :=
  fderiv ℝ f x (Pi.single j (1 : ℝ))

/-- Gradient `∇f(x) = (∂₀ f(x), ∂₁ f(x), ∂₂ f(x))`. -/
def gradK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (x : R3) : Fin 3 → E := fun j => pd f j x

/-- Divergence `∇ · F(x) = ∂₀ F₀ + ∂₁ F₁ + ∂₂ F₂`. -/
def divK {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (F : R3 → Fin 3 → K) (x : R3) : K := ∑ i : Fin 3, pd F i x i

/-- Curl `∇ × F = (∂₁ F₂ - ∂₂ F₁, ∂₂ F₀ - ∂₀ F₂, ∂₀ F₁ - ∂₁ F₀)`. -/
def curlK {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (F : R3 → Fin 3 → K) (x : R3) : Fin 3 → K :=
  ![pd F 1 x 2 - pd F 2 x 1, pd F 2 x 0 - pd F 0 x 2, pd F 0 x 1 - pd F 1 x 0]

/-- Laplacian `∇² F(x) = ∑ⱼ ∂ⱼ ∂ⱼ F(x)` (componentwise for vector fields). -/
def lap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : R3 → E) (x : R3) : E :=
  ∑ j : Fin 3, pd (fun y => pd F j y) j x

/-- Open Euclidean ball `{x : |x| < a}`. -/
def ballE (a : ℝ) : Set R3 := {x | normSq x < a ^ 2}

/-- Closed Euclidean ball `{x : |x| ≤ a}`. -/
def closedBallE (a : ℝ) : Set R3 := {x | normSq x ≤ a ^ 2}

/-! ### Steenbeck–Krause–Rädler -/

/-- First-order-smoothing mean electromotive force at `(x, t)` in the perfectly conducting
limit: with `b'(x, t) = ∫_0^∞ ∇ × (u'(·, t - τ) × B̄)(x) dτ` (the solution of
`∂_t b' = ∇ × (u' × B̄)` once `∇ × (u' × b' - ⟨u' × b'⟩)` is dropped), the expectation is
taken inside the `τ`-integral:
`ℰ(x, t) = ∫_0^∞ E[u'(x, t) × ∇ × (u'(·, t - τ) × B̄)(x)] dτ`. -/
def fosaEMF {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs) (u : Ωs → ℝ → R3 → R3)
    (Bbar : R3 → R3) (t : ℝ) (x : R3) : R3 :=
  ∫ τ in Ioi (0 : ℝ),
    ∫ ω, cross (u ω t x) (curlK (fun y => cross (u ω (t - τ) y) (Bbar y)) x) ∂P

/-- Alpha coefficient `α = -(1/3) ∫_0^∞ E[u'(x, t) · ω'(x, t - τ)] dτ`, `ω' = ∇ × u'`. -/
def alphaCoef {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs) (u : Ωs → ℝ → R3 → R3)
    (t : ℝ) (x : R3) : ℝ :=
  -(1 / 3 : ℝ) * ∫ τ in Ioi (0 : ℝ), ∫ ω, dotK (u ω t x) (curlK (u ω (t - τ)) x) ∂P

/-- Turbulent diffusivity `β = (1/3) ∫_0^∞ E[u'(x, t) · u'(x, t - τ)] dτ`. -/
def betaCoef {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs) (u : Ωs → ℝ → R3 → R3)
    (t : ℝ) (x : R3) : ℝ :=
  (1 / 3 : ℝ) * ∫ τ in Ioi (0 : ℝ), ∫ ω, dotK (u ω t x) (u ω (t - τ) x) ∂P

/-- Slowly varying mean field, taken to first order in the scale separation: the affine
field `B̄(x) = B₀ + G x`. -/
def affineField (B₀ : R3) (G : Matrix (Fin 3) (Fin 3) ℝ) (x : R3) : R3 :=
  B₀ + G.mulVec x

/-- Real helical Fourier mode `B̄(x, t) = Re[B̂ e^{i k · x + p t}]` with real growth rate `p`. -/
def helicalMode (Bh : Fin 3 → ℂ) (k : R3) (p t : ℝ) (x : R3) : R3 :=
  fun j => (Bh j * Complex.exp (Complex.I * ((dotK k x : ℝ) : ℂ) + ((p * t : ℝ) : ℂ))).re

/-- Alpha-squared growth rate `p = |α| k - η_T k²` of a helical mode of wavenumber `k`. -/
def alphaSquaredGrowth (α ηT k : ℝ) : ℝ := |α| * k - ηT * k ^ 2

/-- **Steenbeck–Krause–Rädler mean-field alpha-effect dynamo theorem.**
Let `u'` be a zero-mean random velocity field on a probability space, smooth and
incompressible pathwise, statistically homogeneous and stationary (its law is invariant
under space-time translations), isotropic (law invariant under proper rotations
`u ↦ R u(·, Rᵀ ·)`, `RᵀR = 1`, `det R = 1`) but not mirror-symmetric (law not invariant
under parity `u ↦ -u(·, -·)`), with square-integrable values and gradients and
correlations integrable in the time lag. Then:
1. Under first-order smoothing in the perfectly conducting limit, for a slowly varying
   (affine, `∇ · B̄ = 0`) mean field the mean EMF is `ℰ = α B̄ - β ∇ × B̄` with
   `α = -(1/3) ∫_0^∞ ⟨u'(x,t) · ω'(x,t-τ)⟩ dτ`, `β = (1/3) ∫_0^∞ ⟨u'(x,t) · u'(x,t-τ)⟩ dτ`.
2. `α` and `β` are constants (independent of `x` and `t`).
3. For constant `α`, `β` and solenoidal `B̄`, `∇ × (α B̄ - β ∇ × B̄) = α ∇ × B̄ + β ∇² B̄`, so
   with `η_T = η + β` the mean induction equation
   `∂_t B̄ = ∇ × ℰ + η ∇² B̄` becomes `∂_t B̄ = α ∇ × B̄ + η_T ∇² B̄`, `∇ · B̄ = 0`.
4. (alpha-squared dynamo) For `α ≠ 0`, `η_T > 0` and `k ∈ ℝ³ \ {0}`, there are nonzero
   `B̂ ∈ ℂ³` with `i k × B̂ = sgn(α) |k| B̂`; every such helical mode
   `Re[B̂ e^{i k · x + p t}]` with `p = |α| |k| - η_T |k|²` is an exact solution, and
   `p > 0` whenever `0 < |k| < |α| / η_T`.

Sources: M. Steenbeck, F. Krause and K.-H. Rädler, *Berechnung der mittleren
Lorentz-Feldstärke für ein elektrisch leitendes Medium in turbulenter, durch
Coriolis-Kräfte beeinflußter Bewegung*, Zeitschrift für Naturforschung A 21 (1966);
H. K. Moffatt, *Magnetic Field Generation in Electrically Conducting Fluids*, Cambridge
University Press (1978); F. Krause and K.-H. Rädler, *Mean-Field Magnetohydrodynamics and
Dynamo Theory*, Pergamon (1980). -/
public theorem_wanted steenbeck_krause_radler_mean_field_alpha
    {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs) [IsProbabilityMeasure P]
    (u : Ωs → ℝ → R3 → R3)
    (hsmooth : ∀ ω, ∀ n : ℕ, ContDiff ℝ n (fun q : ℝ × R3 => u ω q.1 q.2))
    (hmeas : ∀ t x, Measurable (fun ω => u ω t x))
    (hdiv : ∀ ω t x, divK (u ω t) x = 0)
    (hmean : ∀ t x, ∫ ω, u ω t x ∂P = 0)
    (hhom : ∀ (h : R3) (s : ℝ),
      P.map (fun ω => u ω) = P.map (fun ω => fun t x => u ω (t + s) (x + h)))
    (hiso : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R.transpose * R = 1 → R.det = 1 →
      P.map (fun ω => u ω) =
        P.map (fun ω => fun t x => R.mulVec (u ω t (R.transpose.mulVec x))))
    (hnotMirror : P.map (fun ω => u ω) ≠ P.map (fun ω => fun t x => -(u ω t (-x))))
    (hsq : ∀ (t s : ℝ) (x y : R3) (i j : Fin 3),
      Integrable (fun ω => u ω t x i * u ω s y j) P)
    (hsqd : ∀ (t s : ℝ) (x y : R3) (i j l : Fin 3),
      Integrable (fun ω => u ω t x i * pd (u ω s) l y j) P)
    (hcorr : ∀ (t : ℝ) (x : R3) (i j : Fin 3),
      IntegrableOn (fun τ => ∫ ω, u ω t x i * u ω (t - τ) x j ∂P) (Ioi 0) ∧
      ∀ l : Fin 3,
        IntegrableOn (fun τ => ∫ ω, u ω t x i * pd (u ω (t - τ)) l x j ∂P) (Ioi 0)) :
    (∀ (B₀ : R3) (G : Matrix (Fin 3) (Fin 3) ℝ), G 0 0 + G 1 1 + G 2 2 = 0 →
      ∀ (t : ℝ) (x : R3),
        fosaEMF P u (affineField B₀ G) t x =
          alphaCoef P u t x • affineField B₀ G x -
            betaCoef P u t x • curlK (affineField B₀ G) x) ∧
    (∀ (t s : ℝ) (x y : R3),
      alphaCoef P u t x = alphaCoef P u s y ∧ betaCoef P u t x = betaCoef P u s y) ∧
    (∀ (α β : ℝ) (B : R3 → R3), (∀ n : ℕ, ContDiff ℝ n B) → (∀ x, divK B x = 0) →
      ∀ x, curlK (fun y => α • B y - β • curlK B y) x = α • curlK B x + β • lap B x) ∧
    (∀ α ηT : ℝ, α ≠ 0 → 0 < ηT → ∀ k : R3, k ≠ 0 →
      (∃ Bh : Fin 3 → ℂ, Bh ≠ 0 ∧
        cross (fun j => Complex.I * (k j : ℂ)) Bh = ((|α| / α * eNorm k : ℝ) : ℂ) • Bh) ∧
      (∀ Bh : Fin 3 → ℂ,
        cross (fun j => Complex.I * (k j : ℂ)) Bh = ((|α| / α * eNorm k : ℝ) : ℂ) • Bh →
        ∀ (t : ℝ) (x : R3),
          deriv (fun s => helicalMode Bh k (alphaSquaredGrowth α ηT (eNorm k)) s x) t =
            α • curlK (helicalMode Bh k (alphaSquaredGrowth α ηT (eNorm k)) t) x +
              ηT • lap (helicalMode Bh k (alphaSquaredGrowth α ηT (eNorm k)) t) x ∧
          divK (helicalMode Bh k (alphaSquaredGrowth α ηT (eNorm k)) t) x = 0) ∧
      (eNorm k < |α| / ηT → 0 < alphaSquaredGrowth α ηT (eNorm k)))

/-! ### Taylor's constraint -/

/-- Point `(s cos φ, s sin φ, z)` with cylindrical coordinates `(s, φ, z)`. -/
def cylPoint (s φ z : ℝ) : R3 := ![s * Real.cos φ, s * Real.sin φ, z]

/-- Azimuthal component `v_φ = -sin φ v₀ + cos φ v₁` of `v` at azimuth `φ`. -/
def azimuthal (v : R3) (φ : ℝ) : ℝ := -(Real.sin φ * v 0) + Real.cos φ * v 1

/-- Integral of the azimuthal component of `F` over the geostrophic cylinder
`C(s) = {s' = s, 0 ≤ φ < 2π, |z| < √(a² - s²)}` with area element `dS = s dφ dz`. -/
def geostrophicCylinderIntegral (a s : ℝ) (F : R3 → R3) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ z in (-Real.sqrt (a ^ 2 - s ^ 2))..(Real.sqrt (a ^ 2 - s ^ 2)),
      azimuthal (F (cylPoint s φ z)) φ * s

/-- Lorentz force density `J × B` with current `J = μ₀⁻¹ ∇ × B`. -/
def lorentzForce (μ₀ : ℝ) (B : R3 → R3) (x : R3) : R3 :=
  cross (μ₀⁻¹ • curlK B x) (B x)

/-- **Taylor's constraint for magnetostrophic dynamos.**
A Boussinesq conducting fluid of uniform reference density `ρ₀ > 0` fills `|x| < a`,
rotating with `Ω = Ω ẑ`. Let `u`, `B`, the reduced pressure `p` and buoyancy `Θ` be smooth
on `|x| ≤ a` at every time, with `∇ · u = 0` in the ball and `u · n = 0` on `|x| = a`; let
`J = μ₀⁻¹ ∇ × B` and gravity be central, `g = -g(r) r̂`. If the magnetostrophic balance
`2 ρ₀ Ω × u = -∇p + J × B + ρ₀ Θ g(r) r̂` holds in the ball (away from the origin, where
`r̂` is undefined), then `∫_{C(s)} (J × B)_φ dS = 0` for every `0 < s < a` and every time.

Sources: J. B. Taylor, *The magneto-hydrodynamics of a rotating fluid and the earth's
dynamo problem*, Proceedings of the Royal Society of London A 274 (1963); H. K. Moffatt and
E. Dormy, *Self-Exciting Fluid Dynamos*, Cambridge University Press (2019). -/
public theorem_wanted taylor_constraint_geostrophic_dynamos
    (a ρ₀ Ω μ₀ : ℝ) (g : ℝ → ℝ) (u B : ℝ → R3 → R3) (p Θ : ℝ → R3 → ℝ)
    (ha : 0 < a) (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀)
    (hu : ∀ (t : ℝ) (n : ℕ), ContDiffOn ℝ n (u t) (closedBallE a))
    (hB : ∀ (t : ℝ) (n : ℕ), ContDiffOn ℝ n (B t) (closedBallE a))
    (hp : ∀ (t : ℝ) (n : ℕ), ContDiffOn ℝ n (p t) (closedBallE a))
    (hΘ : ∀ (t : ℝ) (n : ℕ), ContDiffOn ℝ n (Θ t) (closedBallE a))
    (hdiv : ∀ t, ∀ x ∈ ballE a, divK (u t) x = 0)
    (htan : ∀ t x, normSq x = a ^ 2 → dotK (u t x) x = 0)
    (hbal : ∀ t, ∀ x ∈ ballE a, x ≠ 0 →
      (2 * ρ₀) • cross ![0, 0, Ω] (u t x) =
        -gradK (p t) x + lorentzForce μ₀ (B t) x +
          (ρ₀ * Θ t x * g (eNorm x) / eNorm x) • x) :
    ∀ t, ∀ s ∈ Ioo 0 a, geostrophicCylinderIntegral a s (lorentzForce μ₀ (B t)) = 0

/-! ### Busse's columnar convection -/

/-- Rotation by angle `α` about the `z`-axis acting on points of `ℝ³`. -/
def rotZ (α : ℝ) (x : R3) : R3 :=
  ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]

/-- Rotation by angle `α` about the `z`-axis acting on complex vectors `ℂ³`. -/
def rotZC (α : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(Real.cos α : ℂ) * v 0 - (Real.sin α : ℂ) * v 1,
    (Real.sin α : ℂ) * v 0 + (Real.cos α : ℂ) * v 1, v 2]

/-- Azimuthal phase factor `e^{i m α}`. -/
def azPhase (m : ℤ) (α : ℝ) : ℂ := Complex.exp (Complex.I * (((m : ℝ) * α : ℝ) : ℂ))

/-- A real point viewed as a complex vector. -/
def toC3 (x : R3) : Fin 3 → ℂ := fun i => (x i : ℂ)

/-- Unit vector `ẑ` in `ℂ³`. -/
def ezC : Fin 3 → ℂ := ![0, 0, 1]

/-- Tangential traction `S x - (x · S x) x` of a velocity field `U` at a point `x` of the
unit sphere, with strain `S_{ij} = (∂_j U_i + ∂_i U_j) / 2`; it vanishes on a stress-free
boundary. -/
def tangentialTraction (U : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  let Sx : Fin 3 → ℂ := fun i => ∑ j : Fin 3, (1 / 2 : ℂ) * (pd U j x i + pd U i x j) * (x j : ℂ)
  Sx - dotK (toC3 x) Sx • toC3 x

/-- Marginal normal mode of rotating internally heated convection in the unit sphere, in
units of length `r_o` and time `r_o² / ν` (temperature scaled by `β r_o²`): smooth fields
`(U, Θ, P) ∝ e^{i m φ}` (`F(R_α x) = e^{i m α} R_α F(x)`) with nonzero temperature perturbation
`Θ` and growth rate `σ = i ω` (`Re σ = 0`) solving, in `|x| < 1`,
`σ U + (2/E) ẑ × U = -∇P + ∇² U + (Ra/Pr) Θ x`, `∇ · U = 0`,
`σ Θ - x · U = Pr⁻¹ ∇² Θ` (the linearization about `T₀ = -β r²/2` with gravity
`-g₀ (r/r_o) r̂`), and on `|x| = 1` the impermeable isothermal conditions `x · U = 0`,
`Θ = 0` together with no-slip `U = 0` (when `noSlip`) or stress-free zero tangential
traction (otherwise). -/
def IsBusseMarginalMode (noSlip : Bool) (E Pr Ra : ℝ) (m : ℤ) (ω : ℝ) : Prop :=
  ∃ (U : R3 → Fin 3 → ℂ) (Θ Pp : R3 → ℂ),
    (∀ n : ℕ, ContDiff ℝ n U) ∧ (∀ n : ℕ, ContDiff ℝ n Θ) ∧ (∀ n : ℕ, ContDiff ℝ n Pp) ∧
    (∃ x ∈ ballE 1, Θ x ≠ 0) ∧
    (∀ (α : ℝ) (x : R3), U (rotZ α x) = azPhase m α • rotZC α (U x) ∧
      Θ (rotZ α x) = azPhase m α * Θ x ∧ Pp (rotZ α x) = azPhase m α * Pp x) ∧
    (∀ x ∈ ballE 1,
      ((ω : ℂ) * Complex.I) • U x + ((2 / E : ℝ) : ℂ) • cross ezC (U x) =
        -gradK Pp x + lap U x + ((Ra / Pr : ℝ) : ℂ) • (Θ x • toC3 x) ∧
      divK U x = 0 ∧
      (ω : ℂ) * Complex.I * Θ x - dotK (toC3 x) (U x) = ((1 / Pr : ℝ) : ℂ) * lap Θ x) ∧
    (∀ x : R3, normSq x = 1 →
      dotK (toC3 x) (U x) = 0 ∧ Θ x = 0 ∧
      (noSlip = true → U x = 0) ∧ (noSlip = false → tangentialTraction U x = 0))

/-- Critical Rayleigh number `Ra_c(E, Pr)`: the smallest positive `Ra` at which some
normal mode `e^{i m φ + σ t}` has `Re σ = 0`. -/
def busseCriticalRayleigh (noSlip : Bool) (E Pr : ℝ) : ℝ :=
  sInf {Ra : ℝ | 0 < Ra ∧ ∃ (m : ℤ) (ω : ℝ), IsBusseMarginalMode noSlip E Pr Ra m ω}

/-- **Busse's columnar convection onset in a rapidly rotating sphere.**
For a Boussinesq fluid in `r < r_o` rotating with `Ω ẑ`, gravity `-g₀ (r/r_o) r̂`, uniform
internal heating (`T₀ = -β r²/2`, `β > 0`), impermeable isothermal boundary, either
no-slip or stress-free, with `E = ν/(Ω r_o²)`, `Pr = ν/κ`, `Ra = α β g₀ r_o⁵/(ν κ)`, at
fixed `Pr` there are positive constants `C_R(Pr)`, `C_m(Pr)`, `C_ω(Pr)` such that, as
`E → 0`, the critical mode exists, `Ra_c ~ C_R E^{-4/3}`, `m_c ~ C_m E^{-1/3}` and
`|Im σ_c| ~ C_ω (ν/r_o²) E^{-2/3}`, and the critical mode drifts prograde (phase speed
`-ω/m > 0`). The `E^{-1/3}` azimuthal wavenumber is the `E^{1/3} r_o` column width.

Sources: F. H. Busse, *Thermal instabilities in rapidly rotating systems*, Journal of
Fluid Mechanics 44 (1970); C. A. Jones, A. M. Soward and A. I. Mussa, *The onset of
thermal convection in a rapidly rotating sphere*, Journal of Fluid Mechanics 405 (2000);
E. Dormy, A. M. Soward, C. A. Jones, D. Jault and P. Cardin, *The onset of thermal
convection in rotating spherical shells*, Journal of Fluid Mechanics 501 (2004). -/
public theorem_wanted busse_columnar_rotating_sphere_convection
    (noSlip : Bool) (Pr : ℝ) (hPr : 0 < Pr) :
    ∃ CR Cm Cω : ℝ, 0 < CR ∧ 0 < Cm ∧ 0 < Cω ∧
      (∀ᶠ E in nhdsWithin 0 (Ioi 0), ∃ (m : ℤ) (ω : ℝ),
        IsBusseMarginalMode noSlip E Pr (busseCriticalRayleigh noSlip E Pr) m ω) ∧
      Tendsto (fun E => busseCriticalRayleigh noSlip E Pr * E ^ ((4 : ℝ) / 3))
        (nhdsWithin 0 (Ioi 0)) (nhds CR) ∧
      ∀ (mc : ℝ → ℤ) (ωc : ℝ → ℝ),
        (∀ᶠ E in nhdsWithin 0 (Ioi 0),
          IsBusseMarginalMode noSlip E Pr (busseCriticalRayleigh noSlip E Pr) (mc E) (ωc E)) →
        Tendsto (fun E => |((mc E : ℤ) : ℝ)| * E ^ ((1 : ℝ) / 3))
          (nhdsWithin 0 (Ioi 0)) (nhds Cm) ∧
        Tendsto (fun E => |ωc E| * E ^ ((2 : ℝ) / 3)) (nhdsWithin 0 (Ioi 0)) (nhds Cω) ∧
        (∀ᶠ E in nhdsWithin 0 (Ioi 0), ((mc E : ℤ) : ℝ) * ωc E < 0)

/-! ### Chandrasekhar's onset theorems -/

/-- Horizontal normal mode `F(z) e^{i(k_x x + k_y y)}` on the layer. -/
def layerMode {E : Type*} [AddCommGroup E] [Module ℂ E] (F : ℝ → E) (kx ky : ℝ)
    (x : R3) : E :=
  Complex.exp (Complex.I * ((kx * x 0 + ky * x 1 : ℝ) : ℂ)) • F (x 2)

/-- Stationary rotating normal mode of horizontal wavenumber `a`, in units of depth `d`,
velocity `κ/d` and temperature `ΔT`: smooth nonzero profiles with
`Ta^{1/2} ẑ × u = -∇p + ∇² u + Ra θ ẑ`, `∇ · u = 0`, `∇² θ + w = 0` in `0 < z < 1`, and
stress-free isothermal boundaries `w = ∂_z u_x = ∂_z u_y = θ = 0` at `z = 0, 1`. -/
def RotatingStationaryMode (Ta a Ra : ℝ) : Prop :=
  ∃ kx ky : ℝ, kx ^ 2 + ky ^ 2 = a ^ 2 ∧
  ∃ (Uh : ℝ → Fin 3 → ℂ) (Th Ph : ℝ → ℂ),
    (∀ n : ℕ, ContDiff ℝ n Uh) ∧ (∀ n : ℕ, ContDiff ℝ n Th) ∧ (∀ n : ℕ, ContDiff ℝ n Ph) ∧
    (∃ z ∈ Ioo (0 : ℝ) 1, Uh z ≠ 0 ∨ Th z ≠ 0) ∧
    (∀ x : R3, x 2 ∈ Ioo (0 : ℝ) 1 →
      ((Real.sqrt Ta : ℝ) : ℂ) • cross ezC (layerMode Uh kx ky x) =
        -gradK (layerMode Ph kx ky) x + lap (layerMode Uh kx ky) x +
          (Ra : ℂ) • (layerMode Th kx ky x • ezC) ∧
      divK (layerMode Uh kx ky) x = 0 ∧
      lap (layerMode Th kx ky) x + layerMode Uh kx ky x 2 = 0) ∧
    (∀ z : ℝ, z = 0 ∨ z = 1 →
      Uh z 2 = 0 ∧ deriv (fun w => Uh w 0) z = 0 ∧ deriv (fun w => Uh w 1) z = 0 ∧
      Th z = 0)

/-- Stationary hydromagnetic normal mode of horizontal wavenumber `a` (field perturbation
scaled by `B₀ κ/η`): smooth profiles with nonzero vertical velocity and
`0 = -∇p + ∇² u + Ra θ ẑ + Q ∂_z b`, `∇² b + ∂_z u = 0`, `∇ · u = ∇ · b = 0`,
`∇² θ + w = 0` in `0 < z < 1`; stress-free isothermal boundaries and the idealized
condition `∂_z b_z = 0` at `z = 0, 1`. -/
def HydromagneticStationaryMode (Q a Ra : ℝ) : Prop :=
  ∃ kx ky : ℝ, kx ^ 2 + ky ^ 2 = a ^ 2 ∧
  ∃ (Uh Bh : ℝ → Fin 3 → ℂ) (Th Ph : ℝ → ℂ),
    (∀ n : ℕ, ContDiff ℝ n Uh) ∧ (∀ n : ℕ, ContDiff ℝ n Bh) ∧
    (∀ n : ℕ, ContDiff ℝ n Th) ∧ (∀ n : ℕ, ContDiff ℝ n Ph) ∧
    (∃ z ∈ Ioo (0 : ℝ) 1, Uh z 2 ≠ 0) ∧
    (∀ x : R3, x 2 ∈ Ioo (0 : ℝ) 1 →
      -gradK (layerMode Ph kx ky) x + lap (layerMode Uh kx ky) x +
          (Ra : ℂ) • (layerMode Th kx ky x • ezC) +
          (Q : ℂ) • pd (layerMode Bh kx ky) 2 x = 0 ∧
      lap (layerMode Bh kx ky) x + pd (layerMode Uh kx ky) 2 x = 0 ∧
      divK (layerMode Uh kx ky) x = 0 ∧ divK (layerMode Bh kx ky) x = 0 ∧
      lap (layerMode Th kx ky) x + layerMode Uh kx ky x 2 = 0) ∧
    (∀ z : ℝ, z = 0 ∨ z = 1 →
      Uh z 2 = 0 ∧ deriv (fun w => Uh w 0) z = 0 ∧ deriv (fun w => Uh w 1) z = 0 ∧
      Th z = 0 ∧ deriv (fun w => Bh w 2) z = 0)

/-- Rotating marginal curve `Ra(a) = ((π² + a²)³ + π² Ta) / a²`. -/
def rotatingMarginal (Ta a : ℝ) : ℝ :=
  ((Real.pi ^ 2 + a ^ 2) ^ 3 + Real.pi ^ 2 * Ta) / a ^ 2

/-- Hydromagnetic marginal curve `Ra(a) = (π² + a²) ((π² + a²)² + π² Q) / a²`. -/
def hydromagneticMarginal (Q a : ℝ) : ℝ :=
  (Real.pi ^ 2 + a ^ 2) * ((Real.pi ^ 2 + a ^ 2) ^ 2 + Real.pi ^ 2 * Q) / a ^ 2

/-- Rotating critical Rayleigh number `Ra_c(Ta) = inf_{a > 0} Ra(a)`. -/
def rotatingCritical (Ta : ℝ) : ℝ := sInf (rotatingMarginal Ta '' Ioi 0)

/-- Hydromagnetic critical Rayleigh number `Ra_c(Q) = inf_{a > 0} Ra(a)`. -/
def hydromagneticCritical (Q : ℝ) : ℝ := sInf (hydromagneticMarginal Q '' Ioi 0)

/-- **Chandrasekhar's onset theorems for rotating and hydromagnetic convection.**
For a horizontally unbounded Boussinesq layer heated from below with stress-free isothermal
boundaries, `Ra = g α ΔT d³/(ν κ)`, `Ta = 4 Ω² d⁴/ν²`, `Q = B₀² d²/(μ₀ ρ ν η)`, and
stationary onset (exchange of stabilities; only stationary modes are considered):
1. Rotation: for each wavenumber `a > 0`, the least `Ra` with a stationary mode is
   `Ra(a) = ((π² + a²)³ + π² Ta)/a²`; `Ra_c = min_{a>0} Ra(a)` is attained,
   `Ra_c ~ 3 (π²/2)^{2/3} Ta^{2/3}` and `a_c ~ (π² Ta / 2)^{1/6}` as `Ta → ∞`.
2. Vertical field: the least such `Ra` is `Ra(a) = (π² + a²)((π² + a²)² + π² Q)/a²`;
   `Ra_c` is attained, `Ra_c / (π² Q) → 1` and `a_c ~ (π⁴ Q / 2)^{1/6}` as `Q → ∞`.
3. `Ta = Q = 0` gives `Ra_c = 27 π⁴ / 4`.

Sources: S. Chandrasekhar, *The instability of a layer of fluid heated below and subject to
Coriolis forces*, Proceedings of the Royal Society of London A 217 (1953); S. Chandrasekhar,
*On the inhibition of convection by a magnetic field*, Philosophical Magazine 43 (1952);
S. Chandrasekhar, *Hydrodynamic and Hydromagnetic Stability*, Oxford University Press
(1961). -/
public theorem_wanted chandrasekhar_rotating_hydromagnetic_convection :
    (∀ Ta : ℝ, 0 ≤ Ta → ∀ a : ℝ, 0 < a →
      IsLeast {Ra : ℝ | RotatingStationaryMode Ta a Ra} (rotatingMarginal Ta a)) ∧
    (∀ Q : ℝ, 0 ≤ Q → ∀ a : ℝ, 0 < a →
      IsLeast {Ra : ℝ | HydromagneticStationaryMode Q a Ra} (hydromagneticMarginal Q a)) ∧
    (∀ Ta : ℝ, 0 ≤ Ta → IsLeast (rotatingMarginal Ta '' Ioi 0) (rotatingCritical Ta)) ∧
    (∀ Q : ℝ, 0 ≤ Q → IsLeast (hydromagneticMarginal Q '' Ioi 0) (hydromagneticCritical Q)) ∧
    rotatingCritical 0 = 27 * Real.pi ^ 4 / 4 ∧
    hydromagneticCritical 0 = 27 * Real.pi ^ 4 / 4 ∧
    Tendsto (fun Ta => rotatingCritical Ta /
        (3 * (Real.pi ^ 2 / 2) ^ ((2 : ℝ) / 3) * Ta ^ ((2 : ℝ) / 3))) atTop (nhds 1) ∧
    (∀ ac : ℝ → ℝ, (∀ Ta : ℝ, 0 ≤ Ta →
        0 < ac Ta ∧ rotatingMarginal Ta (ac Ta) = rotatingCritical Ta) →
      Tendsto (fun Ta => ac Ta / (Real.pi ^ 2 * Ta / 2) ^ ((1 : ℝ) / 6)) atTop (nhds 1)) ∧
    Tendsto (fun Q => hydromagneticCritical Q / (Real.pi ^ 2 * Q)) atTop (nhds 1) ∧
    (∀ ac : ℝ → ℝ, (∀ Q : ℝ, 0 ≤ Q →
        0 < ac Q ∧ hydromagneticMarginal Q (ac Q) = hydromagneticCritical Q) →
      Tendsto (fun Q => ac Q / (Real.pi ^ 4 * Q / 2) ^ ((1 : ℝ) / 6)) atTop (nhds 1))

/-! ### Nusselt-number upper bound -/

/-- Periodicity cell `𝒟 = [0, L_x] × [0, L_y] × [0, 1]`. -/
def periodicCell (Lx Ly : ℝ) : Set R3 :=
  {x | x 0 ∈ Icc 0 Lx ∧ x 1 ∈ Icc 0 Ly ∧ x 2 ∈ Icc (0 : ℝ) 1}

/-- Horizontal-periodic slab `ℝ² × [0, 1]`. -/
def slab : Set R3 := {x | x 2 ∈ Icc (0 : ℝ) 1}

/-- Volume average `⟨f⟩ = (L_x L_y)⁻¹ ∫_𝒟 f`. -/
def cellAverage (Lx Ly : ℝ) (f : R3 → ℝ) : ℝ :=
  (Lx * Ly)⁻¹ * ∫ x in periodicCell Lx Ly, f x

/-- Nusselt number `Nu = 1 + limsup_{τ→∞} τ⁻¹ ∫_0^τ ⟨w T⟩ dt`. -/
def nusselt (Lx Ly : ℝ) (u : ℝ → R3 → R3) (T : ℝ → R3 → ℝ) : ℝ :=
  1 + limsup
    (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ, cellAverage Lx Ly (fun x => u t x 2 * T t x))
    atTop

/-- Unit vector `ẑ`. -/
def ez : R3 := ![0, 0, 1]

/-- **Howard–Busse and Doering–Constantin Nusselt-number upper bound.**
For nondimensional Boussinesq convection on `[0, L_x] × [0, L_y] × [0, 1]`, periodic in
`x` and `y`:
`Pr⁻¹ (∂_t u + u · ∇u) + ∇p = ∇² u + Ra T ẑ`, `∇ · u = 0`, `∂_t T + u · ∇T = ∇² T`, with
`u = 0` at `z = 0, 1`, `T = 1` at `z = 0`, `T = 0` at `z = 1`, there is an absolute
constant `c` (independent of `Pr`, `L_x`, `L_y` and the initial data) with
`Nu ≤ c Ra^{1/2}` for every `Ra ≥ 1`. This target covers the smooth (classical) global
solutions, which are in particular Leray–Hopf weak solutions satisfying the energy
inequalities.

Sources: L. N. Howard, *Heat transport by turbulent convection*, Journal of Fluid Mechanics
17 (1963); F. H. Busse, *On Howard's upper bound for heat transport by turbulent
convection*, Journal of Fluid Mechanics 37 (1969); C. R. Doering and P. Constantin,
*Variational bounds on energy dissipation in incompressible flows. III. Convection*,
Physical Review E 53 (1996). -/
public theorem_wanted howard_busse_constantin_doering_nusselt_bound :
    ∃ c : ℝ, ∀ (Pr Lx Ly Ra : ℝ) (u : ℝ → R3 → R3) (p T : ℝ → R3 → ℝ),
      0 < Pr → 0 < Lx → 0 < Ly → 1 ≤ Ra →
      (∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => u q.1 q.2) (Ici 0 ×ˢ slab)) →
      (∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => p q.1 q.2) (Ici 0 ×ˢ slab)) →
      (∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => T q.1 q.2) (Ici 0 ×ˢ slab)) →
      (∀ t x, u t (x + Pi.single 0 Lx) = u t x ∧ u t (x + Pi.single 1 Ly) = u t x ∧
        p t (x + Pi.single 0 Lx) = p t x ∧ p t (x + Pi.single 1 Ly) = p t x ∧
        T t (x + Pi.single 0 Lx) = T t x ∧ T t (x + Pi.single 1 Ly) = T t x) →
      (∀ t > (0 : ℝ), ∀ x : R3, x 2 ∈ Ioo (0 : ℝ) 1 →
        Pr⁻¹ • (deriv (fun s => u s x) t + ∑ j : Fin 3, u t x j • pd (u t) j x) +
            gradK (p t) x = lap (u t) x + (Ra * T t x) • ez ∧
        divK (u t) x = 0 ∧
        deriv (fun s => T s x) t + dotK (u t x) (gradK (T t) x) = lap (T t) x) →
      (∀ t ≥ (0 : ℝ), ∀ x : R3, x 2 = 0 ∨ x 2 = 1 → u t x = 0) →
      (∀ t ≥ (0 : ℝ), ∀ x : R3, x 2 = 0 → T t x = 1) →
      (∀ t ≥ (0 : ℝ), ∀ x : R3, x 2 = 1 → T t x = 0) →
      nusselt Lx Ly u T ≤ c * Real.sqrt Ra

end

end WantedExt.EarthScience.MeanFieldDynamosRotatingConvectionWanted
