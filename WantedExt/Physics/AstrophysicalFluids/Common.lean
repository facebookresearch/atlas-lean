/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Shared concrete definitions for astrophysical fluids, MHD, radiation and N-body statements

Vector calculus on `ℝ³ = EuclideanSpace ℝ (Fin 3)` uses ordinary Fréchet derivatives along the
standard basis vectors `eᵢ = EuclideanSpace.single i 1`.
-/

open MeasureTheory

namespace WantedExt.Physics.AstrophysicalFluids

@[expose] public section

/-- Euclidean three-space `ℝ³`, as `EuclideanSpace ℝ (Fin 3)`. -/
abbrev fluidE3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean plane `ℝ²`, as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev cmPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- The partial derivative `∂ᵢ f x = Df(x) eᵢ` of a function on `ℝ³` with values in a normed
space, along the standard basis vector `eᵢ`. -/
noncomputable def fluidPartial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : fluidE3 → F) (i : Fin 3) (x : fluidE3) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The cross product `u × v = (u₁v₂ - u₂v₁, u₂v₀ - u₀v₂, u₀v₁ - u₁v₀)` on `ℝ³`. -/
noncomputable def fluidCross (u v : fluidE3) : fluidE3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The dot product `u · v = u₀v₀ + u₁v₁ + u₂v₂` on `ℝ³`. -/
def fluidDot (u v : fluidE3) : ℝ := ∑ i : Fin 3, u i * v i

/-- The curl `(∇ × F)ᵢ = ∂_{i+1} F_{i+2} - ∂_{i+2} F_{i+1}` (indices mod 3) of a vector field
on `ℝ³`. -/
noncomputable def fluidCurl (F : fluidE3 → fluidE3) (x : fluidE3) : fluidE3 :=
  WithLp.toLp 2 fun i => fluidPartial F (i + 1) x (i + 2) - fluidPartial F (i + 2) x (i + 1)

/-- The divergence `∇ · F = ∑ᵢ ∂ᵢ Fᵢ` of a vector field on `ℝ³`. -/
noncomputable def fluidDiv (F : fluidE3 → fluidE3) (x : fluidE3) : ℝ :=
  ∑ i : Fin 3, fluidPartial F i x i

/-- The gradient `∇f = (∂₀f, ∂₁f, ∂₂f)` of a scalar function on `ℝ³`. -/
noncomputable def fluidGrad (f : fluidE3 → ℝ) (x : fluidE3) : fluidE3 :=
  WithLp.toLp 2 fun i => fluidPartial f i x

/-- The Laplacian `∇²f = ∑ᵢ ∂ᵢ∂ᵢ f`, componentwise for vector-valued `f`, on `ℝ³`. -/
noncomputable def fluidLaplacian {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : fluidE3 → F) (x : fluidE3) : F :=
  ∑ i : Fin 3, fluidPartial (fun y => fluidPartial f i y) i x

/-- Resistive MHD induction on a set `D` of points for times in `J`, with magnetic diffusivity
`η` (`η = 0` is ideal MHD): `∂ₜB = ∇ × (u × B) + η ∇²B` and `∇ · B = 0`. -/
def mhdInductionOn (η : ℝ) (u B : ℝ → fluidE3 → fluidE3) (D : Set fluidE3) (J : Set ℝ) :
    Prop :=
  ∀ t ∈ J, ∀ x ∈ D,
    deriv (fun s => B s x) t =
        fluidCurl (fun y => fluidCross (u t y) (B t y)) x + η • fluidLaplacian (B t) x ∧
      fluidDiv (B t) x = 0

/-- Steady spherically symmetric Euler flow around a point mass `M` (gravitational constant `G`)
with barotropic pressure law `P = pEOS ρ`: for every `r > 0`, `ρ` and `v` are differentiable at
`r`, mass conservation `d(r² ρ v)/dr = 0` holds, and momentum balance
`ρ v dv/dr = -d(pEOS ∘ ρ)/dr - G M ρ / r²` holds. -/
def fluidSteadySpherical (G M : ℝ) (pEOS : ℝ → ℝ) (ρ v : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r ∧
    deriv (fun s => s ^ 2 * ρ s * v s) r = 0 ∧
    ρ r * v r * deriv v r = -deriv (fun s => pEOS (ρ s)) r - G * M * ρ r / r ^ 2

/-- Newtonian gravitational acceleration of body `i` in a configuration `x` of `N` bodies with
masses `m` in `ℝᵈ`: `∑_{j ≠ i} G mⱼ (xⱼ - xᵢ) / |xⱼ - xᵢ|³`. -/
noncomputable def cmNewtonAccel {d N : ℕ} (G : ℝ) (m : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, if j = i then 0 else (G * m j / ‖x j - x i‖ ^ 3) • (x j - x i)

/-- `q` solves the Newtonian `N`-body problem in `ℝᵈ` on the time set `J`: at every `t ∈ J` the
bodies are pairwise distinct, each `qᵢ` has velocity `q̇ᵢ = deriv qᵢ`, and the velocity has
derivative `q̈ᵢ = ∑_{j ≠ i} G mⱼ (qⱼ - qᵢ) / |qⱼ - qᵢ|³`. -/
def cmNBodySolves {d N : ℕ} (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (J : Set ℝ) : Prop :=
  ∀ t ∈ J, (∀ i j : Fin N, i ≠ j → q t i ≠ q t j) ∧
    ∀ i : Fin N, HasDerivAt (fun s => q s i) (deriv (fun s => q s i) t) t ∧
      HasDerivAt (fun s => deriv (fun s' => q s' i) s) (cmNewtonAccel G m (q t) i) t

/-- The Newtonian force function `U(x) = ∑_{i<j} G mᵢ mⱼ / |xᵢ - xⱼ|`. -/
noncomputable def cmForceFunction {d N : ℕ} (G : ℝ) (m : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then G * m i * m j / ‖x i - x j‖ else 0

/-- The moment of inertia `I(x) = ∑ᵢ mᵢ |xᵢ|²` of a configuration. -/
noncomputable def cmMomentOfInertia {d N : ℕ} (m : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, m i * ‖x i‖ ^ 2

/-- The kinetic energy `K(v) = ½ ∑ᵢ mᵢ |vᵢ|²` of a velocity configuration. -/
noncomputable def cmKinetic {d N : ℕ} (m : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ∑ i : Fin N, m i * ‖v i‖ ^ 2

/-- The total angular momentum `C = ∑ᵢ mᵢ qᵢ × q̇ᵢ` of a configuration in `ℝ³`. -/
noncomputable def cmAngularMomentum {N : ℕ} (m : Fin N → ℝ) (x v : Fin N → fluidE3) : fluidE3 :=
  ∑ i : Fin N, m i • fluidCross (x i) (v i)

/-- The Planck function `B_ν(T) = (2 h ν³ / c²) / (exp (h ν / (k T)) - 1)`. -/
noncomputable def radPlanckB (h c k ν T : ℝ) : ℝ :=
  2 * h * ν ^ 3 / c ^ 2 / (Real.exp (h * ν / (k * T)) - 1)

/-- The exponential integral `E₁(x) = ∫_{w > 1} exp (-x w) / w dw`. -/
noncomputable def radExpIntegralE1 (x : ℝ) : ℝ :=
  ∫ w in Set.Ioi (1 : ℝ), Real.exp (-(x * w)) / w

/-- The Kompaneets photon flux `j[n](x) = x⁴ (∂ₓn + n + n²)`. -/
noncomputable def radKompaneetsFlux (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ 4 * (deriv n x + n x + n x ^ 2)

/-- The Kompaneets operator `K[n](x) = x⁻² ∂ₓ (x⁴ (∂ₓn + n + n²))`. -/
noncomputable def radKompaneetsOp (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x ^ 2)⁻¹ * deriv (fun z => radKompaneetsFlux n z) x

/-- The modified Bessel function of the second kind via its integral representation
`K_ν(x) = ∫_{t > 0} exp (-x cosh t) cosh (ν t) dt` (for `x > 0`). -/
noncomputable def radBesselK (ν x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)

end

end WantedExt.Physics.AstrophysicalFluids
