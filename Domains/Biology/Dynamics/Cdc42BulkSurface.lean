/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bulk-surface Cdc42 model: definitions

The cytosolic space, the Laplace–Beltrami operator on a sphere and the total mass used by the
mass-conservation statement of `WantedExt.Biology.Cdc42BulkSurfaceWanted.totalMass_hasDerivAt_zero`,
and the model itself: the bulk-surface activator–inhibitor system of Borgqvist et al. for Cdc42 on
a ball and its membrane, its dimensionless form on the unit ball and the unit sphere, and the
two-species surface system with a non-local cytosolic level that the source uses for a fast
cytosol.

Solutions are classical: each concentration is a jointly `C²` function on a time set times the
whole space, of which only the restriction to the bulk or to the membrane enters the equations,
as in `totalMass_hasDerivAt_zero`.

## References

* [J. Borgqvist, A. Malik, C. Lundholm, A. Logg, P. Gerlee and M. Cvijovic, *Cell polarisation in a
  bulk-surface model can be driven by both classic and non-classic Turing instability* (Results,
  "The reaction–diffusion model of Cdc42 activation", (1)–(6) and Table 1)][borgqvist2021cell]
-/

@[expose] public section

namespace Domains.Biology.Dynamics.Cdc42BulkSurface

open MeasureTheory

/-- **Three-dimensional cytosolic space.** The Euclidean three-dimensional cytosolic space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- **Laplace–Beltrami operator on a sphere.** The Laplace–Beltrami operator on the radius-`R`
sphere, evaluated using a smooth ambient extension `h`. At `‖x‖ = R > 0`, `n = x / R` is the
outward unit normal and `ΔΓ h = Δ h - D²h(n,n) - (2/R) Dh(n)`. -/
noncomputable def surfaceLaplacian (R : ℝ) (h : Space → ℝ) (x : Space) : ℝ :=
  let n := R⁻¹ • x
  Laplacian.laplacian h x - iteratedFDeriv ℝ 2 h x ![n, n] -
    (2 / R) * fderiv ℝ h x n

/-- **Total Cdc42 mass of the bulk-surface model.** Bulk mass plus membrane mass. The membrane
area integral is parametrized by the unit sphere with Mathlib's area measure and the
radius-squared area scaling. -/
noncomputable def totalMass (R : ℝ) (G A I : ℝ → Space → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Metric.ball (0 : Space) R, G t x) +
    R ^ 2 * ∫ y : Metric.sphere (0 : Space) 1,
      (A t (R • (y : Space)) + I t (R • (y : Space)))
      ∂(volume : Measure Space).toSphere

/-- **Parameters of the bulk-surface Cdc42 model.** The cell radius `R`, the diffusion
coefficients `D_G` of cytosolic GDI-bound Cdc42 and `D_A`, `D_I` of membrane-bound active and
inactive Cdc42, and the six rate constants of the five reactions: influx `k₁` with membrane
capacity `k_max`, dissociation `k₋₁`, activation `k₂`, inactivation `k₋₂` and feedback activation
`k₃`. The fields `km₁` and `km₂` are `k₋₁` and `k₋₂`.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (1)–(3))][borgqvist2021cell]. -/
structure Parameters where
  /-- The cell radius `R`. -/
  R : ℝ
  /-- The diffusion coefficient `D_G` of cytosolic GDI-bound Cdc42. -/
  DG : ℝ
  /-- The diffusion coefficient `D_A` of active membrane-bound Cdc42. -/
  DA : ℝ
  /-- The diffusion coefficient `D_I` of inactive membrane-bound Cdc42. -/
  DI : ℝ
  /-- The influx rate constant `k₁`. -/
  k₁ : ℝ
  /-- The dissociation rate constant `k₋₁`. -/
  km₁ : ℝ
  /-- The membrane capacity `k_max` in the influx rate. -/
  kmax : ℝ
  /-- The activation rate constant `k₂`. -/
  k₂ : ℝ
  /-- The inactivation rate constant `k₋₂`. -/
  km₂ : ℝ
  /-- The feedback activation rate constant `k₃`. -/
  k₃ : ℝ

namespace Parameters

/-- **Positive parameters of the bulk-surface Cdc42 model.** The radius, the three diffusion
coefficients and the six rate constants `k₁, k₋₁, k_max, k₂, k₋₂, k₃` are all positive.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, the sentence after (2))][borgqvist2021cell].
The source states positivity for the six rate constants; the radius and the diffusion
coefficients are positive as a radius and diffusion coefficients. -/
def Positive (p : Parameters) : Prop :=
  0 < p.R ∧ 0 < p.DG ∧ 0 < p.DA ∧ 0 < p.DI ∧ 0 < p.k₁ ∧ 0 < p.km₁ ∧ 0 < p.kmax ∧ 0 < p.k₂ ∧
    0 < p.km₂ ∧ 0 < p.k₃

/-- **Activation kinetics of the bulk-surface Cdc42 model.** The net rate
`F(A, I) = k₂ I - k₋₂ A + k₃ A² I` at which inactive Cdc42 `I` becomes active Cdc42 `A`:
activation, inactivation and feedback activation.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (2)–(3))][borgqvist2021cell]. -/
def reaction (p : Parameters) (A I : ℝ) : ℝ :=
  p.k₂ * I - p.km₂ * A + p.k₃ * A ^ 2 * I

/-- **Membrane influx of the bulk-surface Cdc42 model.** The net flux
`Q(A, I, G) = k₁ G (k_max - (A + I)) - k₋₁ I` of Cdc42 from the cytosol onto the membrane: influx
of GDI-bound Cdc42 `G` into free membrane capacity, minus dissociation of inactive Cdc42 `I`.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (2)–(3))][borgqvist2021cell]. -/
def influx (p : Parameters) (A I G : ℝ) : ℝ :=
  p.k₁ * G * (p.kmax - (A + I)) - p.km₁ * I

end Parameters

/-- **The bulk-surface activator–inhibitor model of Cdc42 polarisation.** Classical solutions,
on a time set `T`, of the source's system (3) on the ball `Ω = {‖x‖ < R}` with membrane
`Γ = {‖x‖ = R}`: the cytosolic GDI-bound Cdc42 `G` diffuses in the bulk,
`∂t G = D_G Δ G` on `Ω`, and its outward flux through the membrane is the influx,
`-D_G ∇G · n = Q(A, I, G)` on `Γ` with `n = x / R`; the membrane-bound active and inactive Cdc42
`A` and `I` satisfy `∂t A = F(A, I) + D_A Δ_Γ A` and `∂t I = -F(A, I) + Q(A, I, G) + D_I Δ_Γ I` on
`Γ`, with `F = Parameters.reaction` and `Q = Parameters.influx`.

`G`, `A` and `I` are jointly `C²` functions on `T × ℝ³`; only the restriction of `G` to the closed
ball and of `A`, `I` to the membrane enter the equations. `Δ_Γ` is `surfaceLaplacian`. The
definition places no condition on the parameters; the source takes them positive
(`Parameters.Positive`).

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (1)–(3))][borgqvist2021cell]. -/
structure IsSolution (p : Parameters) (T : Set ℝ) (G A I : ℝ → Space → ℝ) : Prop where
  /-- `G` is jointly `C²` on `T × ℝ³`. -/
  contDiffOn_G : ContDiffOn ℝ 2 (Function.uncurry G) (T ×ˢ Set.univ)
  /-- `A` is jointly `C²` on `T × ℝ³`. -/
  contDiffOn_A : ContDiffOn ℝ 2 (Function.uncurry A) (T ×ˢ Set.univ)
  /-- `I` is jointly `C²` on `T × ℝ³`. -/
  contDiffOn_I : ContDiffOn ℝ 2 (Function.uncurry I) (T ×ˢ Set.univ)
  /-- Diffusion of `G` in the bulk. -/
  bulk : ∀ t ∈ T, ∀ x ∈ Metric.ball (0 : Space) p.R,
    HasDerivAt (fun s => G s x) (p.DG * Laplacian.laplacian (G t) x) t
  /-- The outward flux of `G` through the membrane is the influx `Q`. -/
  flux : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) p.R,
    -p.DG * fderiv ℝ (G t) x (p.R⁻¹ • x) = p.influx (A t x) (I t x) (G t x)
  /-- The equation for active Cdc42 on the membrane. -/
  active : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) p.R,
    HasDerivAt (fun s => A s x)
      (p.reaction (A t x) (I t x) + p.DA * surfaceLaplacian p.R (A t) x) t
  /-- The equation for inactive Cdc42 on the membrane. -/
  inactive : ∀ t ∈ T, ∀ x ∈ Metric.sphere (0 : Space) p.R,
    HasDerivAt (fun s => I s x)
      (-p.reaction (A t x) (I t x) + p.influx (A t x) (I t x) (G t x) +
        p.DI * surfaceLaplacian p.R (I t) x) t

/-- **Dimensionless parameters of the bulk-surface Cdc42 model.** The reaction strength `γ`, the
relative diffusion coefficients `d` (inactive Cdc42 on the membrane) and `D` (GDI-bound Cdc42 in the
cytosol), the relative influx `c₁`, the relative dissociation `c₋₁`, the relative activation `c₂`
and the membrane capacity `c_max`. The field `cm₁` is `c₋₁`. The source's eighth dimensionless
parameter, `V₀`, enters only the reduced system and is an argument of `IsReducedSolution`.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (4) and Table 1)][borgqvist2021cell]. -/
structure DimensionlessParameters where
  /-- The reaction strength `γ`. -/
  γ : ℝ
  /-- The relative diffusion coefficient `d` of inactive Cdc42 on the membrane. -/
  d : ℝ
  /-- The relative diffusion coefficient `D` of GDI-bound Cdc42 in the cytosol. -/
  D : ℝ
  /-- The relative influx `c₁`. -/
  c₁ : ℝ
  /-- The relative dissociation `c₋₁`. -/
  cm₁ : ℝ
  /-- The relative activation `c₂`. -/
  c₂ : ℝ
  /-- The membrane capacity `c_max`. -/
  cmax : ℝ

namespace DimensionlessParameters

/-- **Dimensionless activation kinetics of the bulk-surface Cdc42 model.**
`f(u, v) = c₂ v - u + u² v`.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (4))][borgqvist2021cell]. -/
def reaction (p : DimensionlessParameters) (u v : ℝ) : ℝ :=
  p.c₂ * v - u + u ^ 2 * v

/-- **Dimensionless membrane influx of the bulk-surface Cdc42 model.**
`q(u, v, V) = c₁ V (c_max - (u + v)) - c₋₁ v`.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (4))][borgqvist2021cell]. -/
def influx (p : DimensionlessParameters) (u v V : ℝ) : ℝ :=
  p.c₁ * V * (p.cmax - (u + v)) - p.cm₁ * v

end DimensionlessParameters

/-- **Dimensionless parameters of a dimensional bulk-surface Cdc42 model.** With
`s = √(k₃ / k₋₂)`: `γ = R² k₋₂ / D_A`, `d = D_I / D_A`, `D = D_G / D_A`,
`c₁ = (k₁ / (R k₋₂)) √(k₋₂ / k₃)`, `c₋₁ = k₋₁ / k₋₂`, `c₂ = k₂ / k₋₂` and `c_max = k_max s`.

The source's Table 1 prints `c₁ = (k₁ / k₋₂) √(k₋₂ / k₃)`, without the factor `1 / R`; the form
here is dimensionless, since `k₁ G` is a surface rate while `G` is a volume concentration.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, Table 1)][borgqvist2021cell]. -/
noncomputable def Parameters.toDimensionless (p : Parameters) : DimensionlessParameters where
  γ := p.R ^ 2 * p.km₂ / p.DA
  d := p.DI / p.DA
  D := p.DG / p.DA
  c₁ := p.k₁ / (p.R * p.km₂) * Real.sqrt (p.km₂ / p.k₃)
  cm₁ := p.km₁ / p.km₂
  c₂ := p.k₂ / p.km₂
  cmax := p.kmax * Real.sqrt (p.k₃ / p.km₂)

/-- **The dimensionless bulk-surface Cdc42 model.** Classical solutions, on a time set `T`, of the
source's system (4) on the unit ball `Ω = {‖y‖ < 1}` with membrane the unit sphere: the cytosolic
level `V` satisfies `∂τ V = D Δ V` on `Ω` and `-D ∇V · n = γ q(u, v, V)` on the sphere, where the
outward normal `n` at a point `y` of the unit sphere is `y` itself; the membrane levels `u` and `v`
satisfy `∂τ u = γ f(u, v) + Δ_Γ u` and `∂τ v = γ (-f(u, v) + q(u, v, V)) + d Δ_Γ v` on the
sphere, with `f = DimensionlessParameters.reaction` and `q = DimensionlessParameters.influx`.

`V`, `u` and `v` are jointly `C²` functions on `T × ℝ³`; only the restriction of `V` to the closed
unit ball and of `u`, `v` to the unit sphere enter the equations. `Δ_Γ` is `surfaceLaplacian 1`.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (4))][borgqvist2021cell]. -/
structure IsDimensionlessSolution (p : DimensionlessParameters) (T : Set ℝ)
    (V u v : ℝ → Space → ℝ) : Prop where
  /-- `V` is jointly `C²` on `T × ℝ³`. -/
  contDiffOn_V : ContDiffOn ℝ 2 (Function.uncurry V) (T ×ˢ Set.univ)
  /-- `u` is jointly `C²` on `T × ℝ³`. -/
  contDiffOn_u : ContDiffOn ℝ 2 (Function.uncurry u) (T ×ˢ Set.univ)
  /-- `v` is jointly `C²` on `T × ℝ³`. -/
  contDiffOn_v : ContDiffOn ℝ 2 (Function.uncurry v) (T ×ˢ Set.univ)
  /-- Diffusion of `V` in the unit ball. -/
  bulk : ∀ τ ∈ T, ∀ y ∈ Metric.ball (0 : Space) 1,
    HasDerivAt (fun s => V s y) (p.D * Laplacian.laplacian (V τ) y) τ
  /-- The outward flux of `V` through the unit sphere is `γ q`. -/
  flux : ∀ τ ∈ T, ∀ y ∈ Metric.sphere (0 : Space) 1,
    -p.D * fderiv ℝ (V τ) y y = p.γ * p.influx (u τ y) (v τ y) (V τ y)
  /-- The equation for the active level `u` on the unit sphere. -/
  active : ∀ τ ∈ T, ∀ y ∈ Metric.sphere (0 : Space) 1,
    HasDerivAt (fun s => u s y)
      (p.γ * p.reaction (u τ y) (v τ y) + surfaceLaplacian 1 (u τ) y) τ
  /-- The equation for the inactive level `v` on the unit sphere. -/
  inactive : ∀ τ ∈ T, ∀ y ∈ Metric.sphere (0 : Space) 1,
    HasDerivAt (fun s => v s y)
      (p.γ * (-p.reaction (u τ y) (v τ y) + p.influx (u τ y) (v τ y) (V τ y)) +
        p.d * surfaceLaplacian 1 (v τ) y) τ

/-- **Cytosolic level of a fast cytosol.** The non-local functional
`V[w] = V₀ - (1 / |Ω|) ∫_Γ w ds` of a membrane density `w`, where `Ω` is the unit ball, `Γ` the
unit sphere with its area measure and `V₀` the total average concentration of Cdc42. Applied to
`w = u + v`, it is the uniform cytosolic level that mass conservation gives when the cytosol is
well mixed.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (5))][borgqvist2021cell]. -/
noncomputable def cytosolicLevel (V₀ : ℝ) (w : Space → ℝ) : ℝ :=
  V₀ - (volume (Metric.ball (0 : Space) 1)).toReal⁻¹ *
    ∫ y : Metric.sphere (0 : Space) 1, w y ∂(volume : Measure Space).toSphere

/-- **The reduced bulk-surface Cdc42 model with a fast cytosol.** Classical solutions, on a time
set `T`, of the source's two-species surface system (6) on the unit sphere `Γ`:
`∂τ u = Δ_Γ u + γ f(u, v)` and `∂τ v = d Δ_Γ v + γ (-f(u, v) + q(u, v, V[u + v]))`, where
`V[u + v]` is `cytosolicLevel V₀` of `u + v` at the same time and `f`, `q` are those of the
dimensionless model.

`u` and `v` are jointly `C²` functions on `T × ℝ³`; only their restrictions to the unit sphere
enter the equations. The source obtains (6) from (4) by letting `D → ∞`, so that the cytosolic
level is spatially uniform; it does not prove a convergence statement, and this definition states
the reduced system only. The parameter `D` of `p` does not enter.

Source: [J. Borgqvist et al., *Cell polarisation in a bulk-surface model can be driven by both
classic and non-classic Turing instability* (Results, (5)–(6))][borgqvist2021cell]. -/
structure IsReducedSolution (p : DimensionlessParameters) (V₀ : ℝ) (T : Set ℝ)
    (u v : ℝ → Space → ℝ) : Prop where
  /-- `u` is jointly `C²` on `T × ℝ³`. -/
  contDiffOn_u : ContDiffOn ℝ 2 (Function.uncurry u) (T ×ˢ Set.univ)
  /-- `v` is jointly `C²` on `T × ℝ³`. -/
  contDiffOn_v : ContDiffOn ℝ 2 (Function.uncurry v) (T ×ˢ Set.univ)
  /-- The equation for the active level `u` on the unit sphere. -/
  active : ∀ τ ∈ T, ∀ y ∈ Metric.sphere (0 : Space) 1,
    HasDerivAt (fun s => u s y)
      (surfaceLaplacian 1 (u τ) y + p.γ * p.reaction (u τ y) (v τ y)) τ
  /-- The equation for the inactive level `v` on the unit sphere. -/
  inactive : ∀ τ ∈ T, ∀ y ∈ Metric.sphere (0 : Space) 1,
    HasDerivAt (fun s => v s y)
      (p.d * surfaceLaplacian 1 (v τ) y +
        p.γ * (-p.reaction (u τ y) (v τ y) +
          p.influx (u τ y) (v τ y) (cytosolicLevel V₀ (fun z => u τ z + v τ z)))) τ

end Domains.Biology.Dynamics.Cdc42BulkSurface
