/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Sachs–Wolfe theorem -/

open Set Matrix
open scoped ContDiff

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- The perturbed spatially flat FLRW metric in longitudinal gauge with amplitude `ε`:
`a(η)² (-(1 + 2εΦ) dη² + (1 - 2εΨ) |dx|²)`. -/
def cosmoNewtonianMetric (a : ℝ → ℝ) (Φ Ψ : (Fin 4 → ℝ) → ℝ) (ε : ℝ) (X : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  a (X 0) ^ 2 • Matrix.diagonal
    (Fin.cons (-(1 + 2 * ε * Φ X)) (fun _ : Fin 3 => 1 - 2 * ε * Ψ X) : Fin 4 → ℝ)

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Sachs–Wolfe theorem.** Units `c = 8πG = 1`. Spatially flat FLRW with linear scalar
perturbations in longitudinal gauge, `g_ε = a²(-(1 + 2εΦ)dη² + (1 - 2εΨ)|dx|²)`
(`cosmoNewtonianMetric`), to first order in `ε`. Photons decouple at conformal time `η_*` and
stream freely along null geodesics `γ_ε` of `g_ε` to the observer at the origin at `η₀`;
the background ray (`ε = 0`) arrives from the direction `n̂` (unit vector), so the emission
point is `x_* = (η₀ - η_*) n̂`. Emitter and observer have peculiar velocities `v_e`, `v_o`,
four-velocities `u = a⁻¹((1 - εΦ)∂_η + ε vⁱ∂ᵢ)` (unit to first order), and measure photon energies
`E = -g_ε(u, γ')`. The observed temperature is `T̄(η_*)(1 + Θ₀) E_o/E_e`, so with
`T̄ ∝ 1/a` the first-order fractional temperature perturbation is
`Θ(n̂) = Θ₀ + d/dε|₀ ln (E_o/E_e)`, which is frequency independent (the spectrum stays
blackbody); the theorem computes this derivative:

`d/dε|₀ ln (E_o/E_e) = Φ(η_*, x_*) - Φ(η₀, 0) + n̂·(v_o - v_e)
  + ∫_{η_*}^{η₀} (Φ' + Ψ')(η, (η₀ - η) n̂) dη`,

the last term being the integrated Sachs–Wolfe effect. Given `Θ₀ = -⅔Φ` (adiabatic superhorizon
matter-dominated initial condition) and `Φ = ⅗𝓡` (constant curvature perturbation with `Φ = Ψ`),
the ordinary Sachs–Wolfe term is `Θ₀ + Φ = ⅓Φ = ⅕𝓡`.

Sources: R. K. Sachs and A. M. Wolfe, "Perturbations of a cosmological model and angular
variations of the microwave background", Astrophys. J. 147 (1967), 73–90 (ADS 1967ApJ...147...73S);
V. Mukhanov, *Physical Foundations of Cosmology*, Cambridge University Press, 2005,
ISBN 978-0-521-56398-7, Chapter 9; S. Weinberg, *Cosmology*, Oxford University Press, 2008,
ISBN 978-0-19-852682-7, Chapter 7. -/
public theorem_wanted sachs_wolfe_formula (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hapos : ∀ η, 0 < a η) (Φ Ψ : (Fin 4 → ℝ) → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (ηs η₀ : ℝ) (hη : ηs < η₀) (n : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) (vo ve : Fin 3 → ℝ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (γ v : ℝ → ℝ → Fin 4 → ℝ) (le : ℝ → ℝ) (l₀ : ℝ)
    (hγ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) (hle : ContDiff ℝ 1 le)
    (hl : ∀ ε ∈ Ioo (-ε₀) ε₀, le ε < l₀)
    (hgeo : ∀ ε ∈ Ioo (-ε₀) ε₀,
      cosmoIsCoordGeodesicOn (cosmoNewtonianMetric a Φ Ψ ε) (γ ε) (v ε) (Icc (le ε) l₀))
    (hnull : ∀ ε ∈ Ioo (-ε₀) ε₀, ∀ s ∈ Icc (le ε) l₀,
      cosmoMatForm (cosmoNewtonianMetric a Φ Ψ ε (γ ε s)) (v ε s) (v ε s) = 0)
    (hobs : ∀ ε ∈ Ioo (-ε₀) ε₀, γ ε l₀ = cosmoPoint η₀ 0)
    (hemit : ∀ ε ∈ Ioo (-ε₀) ε₀, γ ε (le ε) 0 = ηs)
    (hdir : ∃ c : ℝ, 0 < c ∧ v 0 l₀ = cosmoPoint c (-c • n)) :
    let uo := fun ε : ℝ =>
      (1 / a η₀) • cosmoPoint (1 - ε * Φ (cosmoPoint η₀ 0)) (ε • vo)
    let ue := fun ε : ℝ =>
      (1 / a ηs) • cosmoPoint (1 - ε * Φ (γ ε (le ε))) (ε • ve)
    let Eo := fun ε : ℝ =>
      -cosmoMatForm (cosmoNewtonianMetric a Φ Ψ ε (γ ε l₀)) (uo ε) (v ε l₀)
    let Ee := fun ε : ℝ =>
      -cosmoMatForm (cosmoNewtonianMetric a Φ Ψ ε (γ ε (le ε))) (ue ε) (v ε (le ε))
    let xs := cosmoPoint ηs ((η₀ - ηs) • n)
    deriv (fun ε => Real.log (Eo ε / Ee ε)) 0 =
      Φ xs - Φ (cosmoPoint η₀ 0) + ∑ i, n i * (vo i - ve i) +
        ∫ η in ηs..η₀, (cosmoPartial Φ (cosmoPoint η ((η₀ - η) • n)) 0 +
          cosmoPartial Ψ (cosmoPoint η ((η₀ - η) • n)) 0) ∧
    ∀ Θ₀ R : ℝ, Θ₀ = -(2 / 3) * Φ xs → Φ xs = 3 / 5 * R →
      Θ₀ + Φ xs = Φ xs / 3 ∧ Θ₀ + Φ xs = R / 5

end WantedExt.Physics.Cosmology
