/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Stokes flow past a sphere -/

open Filter MeasureTheory
open scoped ContDiff Topology

namespace WantedExt.Physics

/-- The explicit steady Stokes velocity `u` and pressure `p` for a fixed sphere of radius `R > 0`,
viscosity `μ > 0`, ambient pressure `P_infty`, and arbitrary oncoming velocity `U` have these
properties:

1. Both fields are smooth on the punctured Euclidean space. On `D = {x | R < ‖x‖}` they satisfy
   `μ • Δ u = gradient p` and zero divergence, expressed as the trace of `fderiv ℝ u`.
2. The velocity vanishes on `‖x‖ = R`. Along the filter where `‖x‖` tends to infinity, `u` tends
   to `U` and `p` tends to `P_infty`.
3. The Newtonian stress `σ = -p I + μ (Du + Duᵀ)` gives traction
   `σ x (n x) = -P_infty • n x + (3 * μ / (2 * R)) • U` on the sphere, with `n x = R⁻¹ • x`
   pointing from the sphere into the fluid. Here `Du` is the full Fréchet derivative of the
   explicit velocity, and its real adjoint is the transpose.
4. This traction is integrable for the surface area measure `dA`, and its integral is
   `(6 * Real.pi * μ * R) • U`.

The area measure `dA` is `R²` times the pushforward of the standard unit-sphere measure
`volume.toSphere` under dilation by `R`; its total area is `4 * Real.pi * R²`.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Sections 3.4–3.4.1,
Eqs. (3.26)–(3.27), stress tensor (3.5), pp. 77–83,
https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf. -/
public theorem_wanted stokes_flow_past_sphere {R μ P_infty : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    (U : EuclideanSpace ℝ (Fin 3)) :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := {x | R < ‖x‖}
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      U - (3 * R / (4 * ‖x‖)) • (U + (inner ℝ U x / ‖x‖ ^ 2) • x) -
        (R ^ 3 / (4 * ‖x‖ ^ 3)) • (U - (3 * inner ℝ U x / ‖x‖ ^ 2) • x)
    let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      P_infty - (3 * μ * R / 2) * (inner ℝ U x / ‖x‖ ^ 3)
    let σ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
      -(p x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        μ • (fderiv ℝ u x + ContinuousLinearMap.adjoint (fderiv ℝ u x))
    let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => R⁻¹ • x
    let dA : Measure (EuclideanSpace ℝ (Fin 3)) :=
      ENNReal.ofReal (R ^ 2) • Measure.map
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          R • (y : EuclideanSpace ℝ (Fin 3)))
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    ContDiffOn ℝ ∞ u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ContDiffOn ℝ ∞ p ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (∀ x ∈ D, μ • Laplacian.laplacian u x = gradient p x ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ u x).toLinearMap = 0) ∧
    (∀ x, ‖x‖ = R → u x = 0) ∧
    Tendsto u (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 U) ∧
    Tendsto p (comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) (𝓝 P_infty) ∧
    (∀ x, ‖x‖ = R → σ x (n x) = -P_infty • n x + (3 * μ / (2 * R)) • U) ∧
    Integrable (fun x => σ x (n x)) dA ∧
    (∫ x, σ x (n x) ∂dA) = (6 * Real.pi * μ * R) • U

end WantedExt.Physics
