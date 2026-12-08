/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Einstein's effective viscosity of a dilute suspension of rigid spheres -/

open Filter Laplacian Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace WantedExt.Physics

/-- Let `η > 0`, `a > 0` and let `E` be a real symmetric `3 × 3` matrix with `trace E = 0`. In
`ℝ³ = EuclideanSpace ℝ (Fin 3)` let `Ω = {x | a < ‖x‖}` be the liquid region outside a sphere of
radius `a`, with closure `K = {x | a ≤ ‖x‖}`. A pair of a velocity `u : ℝ³ → ℝ³` and a pressure
`p : ℝ³ → ℝ` is called a solution when:

* `u` and `p` are smooth on `K` (`ContDiffOn ℝ ∞`), with derivatives on `K` taken within `K`;
* the Stokes equations `η • Δ u = ∇p` and `∇ · u = ∑ i, ∂ᵢ uᵢ = 0` hold on `Ω`;
* no slip on a rigid sphere: `u x = U + W ⨯₃ x` on `‖x‖ = a` for some constant vectors `U`, `W`;
* `u x - E x → 0` and `p x → 0` as `‖x‖ → ∞` (along `cocompact`);
* the sphere is force-free and torque-free: `∫ σ n dS = 0` and `∫ x ⨯₃ σ n dS = 0` over
  `‖x‖ = a`, where `σ = -p • 1 + η • (∇u + ∇uᵀ)` with `(∇u) i j = ∂ⱼ uᵢ`, and `n = x / a` is the
  normal pointing into the liquid.

Surface integrals over `‖x‖ = a` are written as `a ^ 2` times integrals over the unit sphere,
with `x = a • θ` and `n = θ` for `θ` on the unit sphere, against `σ₁ = volume.toSphere`. This is
the surface-area measure of the unit sphere: Mathlib's `Measure.toSphere` carries the factor
`dim ℝ³ = 3`, so `Measure.toSphere_apply_univ` gives total mass
`σ₁ univ = 3 * volume (ball 0 1) = 3 * (4 * π / 3) = 4 * π`, and `a ^ 2 • σ₁` (transported by
`θ ↦ a • θ`) is the surface measure `dS` on `‖x‖ = a`; no further factor is inserted. The
stresslet of a solution is `S = ∫ (½ (x (σ n)ᵀ + (σ n) xᵀ) - ⅓ (x ⬝ᵥ σ n) • 1) dS` over
`‖x‖ = a`. Then:

1. the solution exists (the explicit solution of the sources) and is unique on `K`;
2. every solution moves rigidly with `U = 0` and `W = 0`;
3. its stresslet is `S = (20 * π / 3 * η * a ^ 3) • E`;
4. (dilute closure) if `E ≠ 0`, `ν ≥ 0` is a number density and `φ = 4 / 3 * π * a ^ 3 * ν`, then
   any `η_eff` whose deviatoric bulk stress `Σ' = (2 * η_eff) • E` obeys the dilute closure
   `Σ' = (2 * η) • E + ν • S` is `η_eff = η * (1 + 5 / 2 * φ)`.

The closure is a modelling assumption that neglects interactions between spheres; it is taken
as a hypothesis and not derived.

Sources: A. Einstein, *Eine neue Bestimmung der Moleküldimensionen*, Ann. Phys. 324 (1906)
289–306, with the correction in Ann. Phys. 339 (1911) 591–592; G. K. Batchelor, *The stress system
in a suspension of force-free particles*, J. Fluid Mech. 41 (1970) 545–570; B. M. Haines and
A. L. Mazzucato, *A proof of Einstein's effective viscosity for a dilute suspension of spheres*,
SIAM J. Math. Anal. 44 (2012) 2120–2145, Section 1 and eqs. (3.3)–(3.5); M. Duerinckx and
A. Gloria, *On Einstein's Effective Viscosity Formula*, Mem. Eur. Math. Soc. 7 (2023),
Sections 1.1 and 2.6 and eq. (1.5). -/
public theorem_wanted einstein_effective_viscosity {η a : ℝ} (hη : 0 < η) (ha : 0 < a)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.IsSymm) (htr : E.trace = 0) :
    let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | a ≤ ‖x‖}
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := {x | a < ‖x‖}
    -- surface-area measure on the unit sphere, total mass `4 * π` (`Measure.toSphere_apply_univ`)
    let σ₁ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    let stress : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun u p x => -(p x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        η • (Matrix.of fun i j => fderivWithin ℝ u K x (EuclideanSpace.single j 1) i +
          fderivWithin ℝ u K x (EuclideanSpace.single i 1) j)
    let traction : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Fin 3 → ℝ :=
      fun u p θ => stress u p (a • (↑θ : EuclideanSpace ℝ (Fin 3))) *ᵥ
        ((↑θ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)
    let IsSol : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → Prop := fun u p =>
      ContDiffOn ℝ ∞ u K ∧ ContDiffOn ℝ ∞ p K ∧
        (∀ x ∈ Ω, η • Δ u x = gradient p x ∧
          ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i = 0) ∧
        (∃ U W : Fin 3 → ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = a →
          (u x : Fin 3 → ℝ) = U + W ⨯₃ (x : Fin 3 → ℝ)) ∧
        Tendsto (fun x => u x - toEuclideanLin E x) (cocompact _) (𝓝 0) ∧
        Tendsto p (cocompact _) (𝓝 0) ∧
        a ^ 2 • ∫ θ, traction u p θ ∂σ₁ = 0 ∧
        a ^ 2 • ∫ θ, ((a • ((↑θ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) ⨯₃ traction u p θ) ∂σ₁ =
          0
    let stresslet : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun u p =>
      Matrix.of fun i j => a ^ 2 * ∫ θ, (let x : Fin 3 → ℝ :=
          a • ((↑θ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)
        (x i * traction u p θ j + traction u p θ i * x j) / 2 -
          (x ⬝ᵥ traction u p θ) / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ∂σ₁
    (∃ u p, IsSol u p) ∧
    (∀ u p u' p', IsSol u p → IsSol u' p' → EqOn u u' K ∧ EqOn p p' K) ∧
    ∀ u p, IsSol u p →
      (∀ U W : Fin 3 → ℝ, (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = a →
          (u x : Fin 3 → ℝ) = U + W ⨯₃ (x : Fin 3 → ℝ)) → U = 0 ∧ W = 0) ∧
        stresslet u p = (20 * π / 3 * η * a ^ 3) • E ∧
        (E ≠ 0 → ∀ ν : ℝ, 0 ≤ ν → let φ := 4 / 3 * π * a ^ 3 * ν
          ∀ (η_eff : ℝ) (Sdev : Matrix (Fin 3) (Fin 3) ℝ), Sdev = (2 * η_eff) • E →
            Sdev = (2 * η) • E + ν • stresslet u p → η_eff = η * (1 + 5 / 2 * φ))

end WantedExt.Physics
