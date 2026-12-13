/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Filter Topology MeasureTheory

namespace WantedExt.Physics

@[expose] public noncomputable def vortexTubeCircle (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

@[expose] public noncomputable def vortexTubeNormal
    (F : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct
    (fderiv ℝ F (z, t) (EuclideanSpace.single 0 1, 0))
    (fderiv ℝ F (z, t) (EuclideanSpace.single 1 1, 0)))

@[expose] public noncomputable def vortexTubeFlux
    (ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    inner ℝ (ω (F (z, t))) (vortexTubeNormal F z t)

@[expose] public noncomputable def vortexTubeArea
    (F : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖vortexTubeNormal F z t‖

@[expose] public noncomputable def vortexTubeCirculation
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    inner ℝ (u (F (vortexTubeCircle θ, t)))
      (deriv (fun r => F (vortexTubeCircle r, t)) θ)

/-- Helmholtz's first and second vortex-tube theorems. Let `U` be open, `u` be `C²` on `U`,
and `ω` be `C¹` on `U`, with `ω = curl u` there. Curl is specified by the coordinate equation
`ω(x)_i = Du(x)(e_{i+1})_{i+2} - Du(x)(e_{i+2})_{i+1}`, with indices in `Fin 3`;
divergence is the trace of `Dω(x)`. All derivatives are ordinary ambient derivatives.
Write `D` for the closed unit disk in `ℝ²`. The tube is parameterized by `F` on
`D × [0,1)`: `F` is `C²` on an open neighborhood `O`, injective on this cylinder,
has bijective derivative there, and maps it into `U`. Thus for `0 ≤ s < t < 1`,
`V = F '' (D × [s,t])` is a compact embedded tube segment with disjoint cross-sectional
disks `S_s` and `S_t` and smooth lateral surface. The oriented area vector on `S_t` is
`N(z,t) = ∂₁F(z,t) × ∂₂F(z,t)`; these are consistent along-tube orientations,
opposite to the outward orientation at one end. The boundary loop is
`θ ↦ F((cos θ, sin θ),t)`, `0 ≤ θ ≤ 2π`, with its induced positive orientation.
Lateral tangency means `ω(F(cos θ,sin θ,t)) · (∂θF × ∂tF) = 0`.

Then `div ω = 0` on `U`, every pair of cross-sections has the same strength
`Γ(t) = ∫_D ω(F(z,t)) · N(z,t) dz`, and `Γ(t)` equals the circulation of `u`
around the boundary of `S_t`. If `Γ(0) ≠ 0`, there is no interior endpoint `a ∈ U`
to which the sections converge uniformly while `ω` is eventually uniformly bounded
on them and their areas `A(t) = ∫_D ‖N(z,t)‖ dz` tend to zero as `t → 1⁻`.
The half-open parameter interval describes a possible endpoint; every closed
subsegment is compact. Smooth embedded disk parameterizations and uniform convergence
of the sections make the geometry and endpoint limit explicit.

Sources: H. Helmholtz, "Über Integrale der hydrodynamischen Gleichungen, welche den
Wirbelbewegungen entsprechen", Journal für die reine und angewandte Mathematik 55,
25–55 (1858), https://doi.org/10.1515/crll.1858.55.25;
G. K. Batchelor, An Introduction to Fluid Dynamics (Cambridge University Press, 1967),
Section 2.6, pp. 92–95, https://doi.org/10.1017/CBO9780511800955;
D. Tong, Fluid Mechanics (University of Cambridge lecture notes), Chapter 2,
Section 2.2.2, p. 30, https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf. -/
public theorem_wanted helmholtz_vortex_tube
    (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (u ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hu : ContDiffOn ℝ 2 u U) (hω : ContDiffOn ℝ 1 ω U)
    (hCurl : ∀ x ∈ U, ω x = WithLp.toLp 2 fun i =>
      fderiv ℝ u x (EuclideanSpace.single (i + 1) 1) (i + 2) -
        fderiv ℝ u x (EuclideanSpace.single (i + 2) 1) (i + 1))
    (F : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3))
    (O : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) (hO : IsOpen O)
    (hCylinder : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ico (0 : ℝ) 1 ⊆ O)
    (hF : ContDiffOn ℝ 2 F O)
    (hEmbedding : InjOn F
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ico (0 : ℝ) 1))
    (hRegular : ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ico (0 : ℝ) 1,
      Function.Bijective (fderiv ℝ F q))
    (hImage : MapsTo F
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ico (0 : ℝ) 1) U)
    (hLateral : ∀ θ : ℝ, ∀ t ∈ Ico (0 : ℝ) 1,
      inner ℝ (ω (F (vortexTubeCircle θ, t)))
        (WithLp.toLp 2 (crossProduct
          (deriv (fun r => F (vortexTubeCircle r, t)) θ)
          (fderiv ℝ F (vortexTubeCircle θ, t) (0, 1)))) = 0) :
    (∀ x ∈ U,
      (fderiv ℝ ω x).toLinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) = 0) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      vortexTubeFlux ω F s = vortexTubeFlux ω F t) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, vortexTubeFlux ω F t = vortexTubeCirculation u F t) ∧
    (vortexTubeFlux ω F 0 ≠ 0 →
      ¬ ∃ (a : EuclideanSpace ℝ (Fin 3)) (M : ℝ), a ∈ U ∧ 0 ≤ M ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (1 : ℝ),
          ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖F (z, t) - a‖ < ε) ∧
        (∀ᶠ t in 𝓝[<] (1 : ℝ),
          ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖ω (F (z, t))‖ ≤ M) ∧
        Tendsto (vortexTubeArea F) (𝓝[<] (1 : ℝ)) (𝓝 0))

end WantedExt.Physics
