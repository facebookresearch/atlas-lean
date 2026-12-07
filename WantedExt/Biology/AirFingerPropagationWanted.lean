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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Steady air-finger propagation into a buckled elastic tube -/

@[expose] public section

namespace WantedExt.Biology.AirFingerPropagationWanted

open Filter Topology MeasureTheory Set
open scoped BigOperators Matrix

abbrev Space := Fin 3 → ℝ
abbrev Coordinates := Fin 2 → ℝ
abbrev Surface := Coordinates → Space
abbrev Tensor := Matrix (Fin 2) (Fin 2) ℝ

/-- Coordinate derivative, with zero-based Cartesian or shell indices. -/
noncomputable def coordinateDeriv {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : (Fin n → ℝ) → V) (i : Fin n) (x : Fin n → ℝ) : V :=
  fderiv ℝ F x (Pi.single i 1)

/-- Euclidean length. -/
noncomputable def length (x : Space) : ℝ := Real.sqrt (dotProduct x x)

/-- Positive axial unit vector; the finger travels in the opposite laboratory direction. -/
def axial : Space := ![0, 0, 1]

/-- The infinite shell's material coordinates. -/
def strip : Set Coordinates := {ζ | ζ 1 ∈ Icc 0 (2 * Real.pi)}

/-- Undeformed midplane, with axial coordinate first. -/
noncomputable def reference : Surface := fun ζ => ![Real.cos (ζ 1), Real.sin (ζ 1), ζ 0]

/-- Deformed midplane. -/
noncomputable def midplane (v : Surface) : Surface := fun ζ => reference ζ + v ζ

/-- Covariant metric induced by a surface. -/
noncomputable def metric (F : Surface) (ζ : Coordinates) : Tensor :=
  fun α β => dotProduct (coordinateDeriv F α ζ) (coordinateDeriv F β ζ)

/-- Oriented area vector, in axial-then-circumferential tangent order. -/
noncomputable def areaVector (F : Surface) (ζ : Coordinates) : Space :=
  crossProduct (coordinateDeriv F 0 ζ) (coordinateDeriv F 1 ζ)

/-- Unit normal; the reference cylinder's normal points inward. -/
noncomputable def normal (F : Surface) (ζ : Coordinates) : Space :=
  (length (areaVector F ζ))⁻¹ • areaVector F ζ

/-- Covariant curvature tensor. -/
noncomputable def curvature (F : Surface) (ζ : Coordinates) : Tensor :=
  fun α β => dotProduct (normal F ζ) (coordinateDeriv (coordinateDeriv F α) β ζ)

/-- Membrane strain. -/
noncomputable def strain (v : Surface) (ζ : Coordinates) : Tensor :=
  fun α β => (metric (midplane v) ζ α β - metric reference ζ α β) / 2

/-- Bending strain, with the source's sign convention. -/
noncomputable def bending (v : Surface) (ζ : Coordinates) : Tensor :=
  fun α β => -(curvature (midplane v) ζ α β - curvature reference ζ α β)

/-- The reference contravariant metric in the shell elasticity tensor. -/
noncomputable def elasticity (ν : ℝ) (ζ : Coordinates) (α β γ δ : Fin 2) : ℝ :=
  let a := (metric reference ζ)⁻¹
  (a α γ * a β δ + a α δ * a β γ +
    (2 * ν / (1 - ν)) * a α β * a γ δ) / (2 * (1 + ν))

/-- Symmetric velocity gradient, without the factor one half. -/
noncomputable def viscous (u : Space → Space) (i j : Fin 3) (x : Space) : ℝ :=
  coordinateDeriv (fun y => u y i) j x + coordinateDeriv (fun y => u y j) i x

/-- Outward free-surface normal for a local defining function negative in the liquid. -/
noncomputable def freeNormal (φ : Space → ℝ) (x : Space) : Space :=
  let g : Space := fun i => coordinateDeriv φ i x
  (length g)⁻¹ • g

/-- Sum of the principal curvatures, with the outward-liquid orientation. -/
noncomputable def freeCurvature (φ : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, coordinateDeriv (fun y => freeNormal φ y i) i x

/-- Bending modulus used to scale the wall traction and external pressure. -/
noncomputable def modulus (R h E ν : ℝ) : ℝ := E * (h / R) ^ 3 / (12 * (1 - ν ^ 2))

/-- Laboratory velocity corresponding to a dimensionless moving-frame velocity. -/
noncomputable def laboratoryVelocity (U : ℝ) (u : Space → Space) (x : Space) : Space :=
  U • (u x - axial)

/-- Dimensional far-ahead area. -/
noncomputable def dimensionalArea (R : ℝ) (D : Set Coordinates) : ℝ :=
  R ^ 2 * volume.real D

/-- Fluid cross-section at a fixed spatial axial coordinate. -/
def crossSection (Ω : Set Space) (s : ℝ) : Set Coordinates :=
  {q | ![q 0, q 1, s] ∈ Ω}

/-- Translationally invariant far-ahead midplane with buckled transverse section. -/
noncomputable def uniformMidplane (c : ℝ → Coordinates) (z : ℝ) : Surface :=
  fun ζ => ![c (ζ 1) 0, c (ζ 1) 1, ζ 0 + z]

/-- Membrane and bending virtual-work density, with the reference area element. -/
noncomputable def elasticWork (R h ν : ℝ) (v : Surface)
    (δγ δκ : Coordinates → Tensor) (ζ : Coordinates) : ℝ :=
  (∑ α, ∑ β, ∑ γ, ∑ δ, elasticity ν ζ α β γ δ *
    (strain v ζ α β * δγ ζ γ δ +
      (h / R) ^ 2 / 12 * bending v ζ α β * δκ ζ γ δ)) *
    Real.sqrt (metric reference ζ).det

/-- Traction virtual-work density, with the deformed area element. -/
noncomputable def tractionWork (R h : ℝ) (v f w : Surface) (ζ : Coordinates) : ℝ :=
  (R / h) * dotProduct (f ζ) (w ζ) * Real.sqrt (metric (midplane v) ζ).det

/-- Periodic geometric variations with actual strain and bending derivatives and finite work
integrals. -/
def Admissible (R h ν : ℝ) (v f w : Surface)
    (δγ δκ : Coordinates → Tensor) : Prop :=
  (∀ s, Function.Periodic (fun θ => w ![s, θ]) (2 * Real.pi)) ∧
  (∀ ζ ∈ strip, DifferentiableAt ℝ w ζ ∧
    ∀ α, DifferentiableAt ℝ (coordinateDeriv w α) ζ) ∧
  (∀ ζ ∈ strip, ∀ α β,
    HasDerivAt (fun (t : ℝ) => strain (fun η => v η + t • w η) ζ α β) (δγ ζ α β) 0 ∧
    HasDerivAt (fun (t : ℝ) => bending (fun η => v η + t • w η) ζ α β) (δκ ζ α β) 0) ∧
  IntegrableOn (elasticWork R h ν v δγ δκ) strip ∧
  IntegrableOn (tractionWork R h v f w) strip

/-- The complete steady Stokes--Kirchhoff--Love model for a semi-infinite inviscid air finger
advancing into an infinitely long buckled elastic tube containing a Newtonian liquid.
The construction specifies the model predicate by its governing equations.

`R, h, E, μ, U, σStar` are dimensional positive constants and `|ν| < 1` is the page's
restriction. Coordinates use length scale `R`, as in the unit-radius `reference`, `h / R`
and `dimensionalArea`. `laboratoryVelocity` converts moving-frame velocities using scale `U`
and frame velocity `-U e₃`; `pb` uses pressure scale `μ U / R`. `bubbleStar` and `externalStar`
are dimensional pressures. `K`, `Pext` and `σ` specify the bending-modulus, external-pressure
and surface-tension scales; `f` is traction per unit deformed area in units of `K`.
`Ω` is the liquid interior, `Γ` its free surface, and `φ` is a regular local defining function
negative on the liquid side. Its normalized gradient gives the outward-liquid normal and
its divergence gives the sum, not the average, of the principal curvatures.

The wall is parametrized by the whole axial line and one angular period. The fields have
classical first and second derivatives where used (smooth local extensions at boundaries);
variations are first variations of the geometry with finite Lebesgue work integrals.
Product-measure integrals on the strip express the displayed double integrals. The
cross-section `Dinf` and its closed noncircular boundary `cinf` describe the uniformly buckled
far-ahead tube: midplane geometry converges through second derivatives to a translationally
invariant state, and liquid sections converge in measure. Velocity convergence is uniform
over liquid points, and the flux is an integral of the actual axial velocity over each liquid
cross-section. Every wall point bounds the liquid, including the film behind the tip.
No slip and traction coupling hold on the entire wall, using its inward normal at the
deformed spatial position. There are no numerical truncation or far-behind end conditions.

Source: A. L. Hazel and M. Heil, "Three-dimensional airway reopening: the steady propagation
of a semi-infinite bubble into a buckled elastic tube", Journal of Fluid Mechanics 478
(2003), 47--70, Section 2, equations (1a)--(8), and Section 2.3.2 (far-ahead area and flux),
https://doi.org/10.1017/s0022112002003452. -/
public def_wanted governingEquations
    (R h E μ U σStar ν bubbleStar externalStar Ainf : ℝ)
    (hR : 0 < R) (hh : 0 < h) (hE : 0 < E) (hμ : 0 < μ)
    (hU : 0 < U) (hσ : 0 < σStar) (hν : |ν| < 1)
    (Ω Γ : Set Space) (φ p : Space → ℝ) (u : Space → Space) (v f : Surface)
    (tip : Space) (Dinf : Set Coordinates) (cinf : ℝ → Coordinates) (zinf : ℝ) :
    let K := modulus R h E ν
    let Ca := μ * U / σStar
    let σ := σStar / (R * K)
    let Pext := externalStar / K
    let pb := bubbleStar / (μ * U / R)
    let wall := midplane v
    {model : Prop // model ↔
      IsOpen Ω ∧ Ω.Nonempty ∧ Γ.Nonempty ∧
      frontier Ω = Γ ∪ wall '' strip ∧
      (∀ ζ ∈ strip, wall ζ ∈ closure Ω) ∧
      (∀ ζ ∈ strip, DifferentiableAt ℝ wall ζ ∧
        ∀ α, DifferentiableAt ℝ (coordinateDeriv wall α) ζ) ∧
      (∀ s, Function.Periodic (fun θ => v ![s, θ]) (2 * Real.pi)) ∧
      (∀ ζ ∈ strip, areaVector wall ζ ≠ 0 ∧
        0 < (metric wall ζ).det ∧ (metric reference ζ).det = 1) ∧
      (∀ x ∈ closure Ω, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ u x ∧
        ∀ i j, DifferentiableAt ℝ (viscous u i j) x) ∧
      (∀ x ∈ Γ, φ x = 0 ∧ (fun i => coordinateDeriv φ i x) ≠ (0 : Space) ∧
        DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (freeNormal φ) x ∧
        ∃ ε > 0, ∀ y, length (y - x) < ε → (y ∈ Ω ↔ φ y < 0)) ∧
      (∀ x ∈ Ω, (∀ i, -coordinateDeriv p i x + ∑ j, coordinateDeriv (viscous u i j) j x = 0) ∧
        ∑ i, coordinateDeriv (fun y => u y i) i x = 0) ∧
      (∀ x ∈ Γ, dotProduct (u x) (freeNormal φ x) = 0 ∧
        ∀ i, -p x * freeNormal φ x i +
          (∑ j, viscous u i j x * freeNormal φ x j) +
          Ca⁻¹ * freeCurvature φ x * freeNormal φ x i = -pb * freeNormal φ x i) ∧
      tip ∈ Γ ∧ tip 2 = 0 ∧ (∀ x ∈ Γ, 0 ≤ x 2) ∧
      (∀ M : ℝ, ∃ x ∈ Γ, M < x 2) ∧
      (∀ ζ ∈ strip, ∃ ε > 0, ∀ t ∈ Ioo 0 ε, wall ζ + t • normal wall ζ ∈ Ω) ∧
      (∀ ζ ∈ strip, u (wall ζ) = coordinateDeriv wall 0 ζ ∧
        ∀ i, f ζ i = Pext * normal wall ζ i - σ * Ca *
          (p (wall ζ) * normal wall ζ i -
            ∑ j, viscous u i j (wall ζ) * normal wall ζ j)) ∧
      (∀ (w : Surface) (δγ δκ : Coordinates → Tensor),
        Admissible R h ν v f w δγ δκ →
        (∫ ζ in strip, elasticWork R h ν v δγ δκ ζ) =
          (h / R) ^ 3 / (12 * (1 - ν ^ 2)) *
            ∫ ζ in strip, tractionWork R h v f w ζ) ∧
      IsOpen Dinf ∧ Dinf.Nonempty ∧ Bornology.IsBounded Dinf ∧ MeasurableSet Dinf ∧
      Function.Periodic cinf (2 * Real.pi) ∧
      (∀ θ, DifferentiableAt ℝ cinf θ ∧ deriv cinf θ ≠ 0 ∧
        DifferentiableAt ℝ (deriv cinf) θ) ∧
      frontier Dinf = cinf '' Icc 0 (2 * Real.pi) ∧
      (¬ ∃ (center : Coordinates) (r : ℝ), 0 < r ∧
        ∀ q ∈ frontier Dinf, ∑ i, (q i - center i) ^ 2 = r ^ 2) ∧
      volume.real Dinf = 4 * Ainf ∧ dimensionalArea R Dinf = 4 * R ^ 2 * Ainf ∧
      (∀ θ ∈ Icc 0 (2 * Real.pi),
        Tendsto (fun s => wall ![s, θ] - s • axial) atBot
          (𝓝 (uniformMidplane cinf zinf ![0, θ])) ∧
        (∀ α, Tendsto (fun s => coordinateDeriv wall α ![s, θ]) atBot
          (𝓝 (coordinateDeriv (uniformMidplane cinf zinf) α ![0, θ]))) ∧
        (∀ α β, Tendsto (fun s =>
          coordinateDeriv (coordinateDeriv wall α) β ![s, θ]) atBot
          (𝓝 (coordinateDeriv (coordinateDeriv (uniformMidplane cinf zinf) α) β ![0, θ])))) ∧
      (∀ ε > 0, ∃ L : ℝ, ∀ x ∈ Ω, x 2 < L → length (u x - axial) < ε) ∧
      (∀ ε > 0, ∃ L : ℝ, ∀ x ∈ Ω, x 2 < L →
        length (laboratoryVelocity U u x) < ε) ∧
      (∀ s : ℝ, volume (crossSection Ω s) ≠ ⊤) ∧
      Tendsto (fun s => volume.real
        ((crossSection Ω s \ Dinf) ∪ (Dinf \ crossSection Ω s))) atBot (𝓝 0) ∧
      Tendsto (fun s => volume.real (crossSection Ω s)) atBot (𝓝 (4 * Ainf)) ∧
      (∀ s : ℝ, IntegrableOn (fun q => u ![q 0, q 1, s] 2) (crossSection Ω s) ∧
        (∫ q in crossSection Ω s, u ![q 0, q 1, s] 2) = 4 * Ainf)}

end WantedExt.Biology.AirFingerPropagationWanted
