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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # von Zeipel's gravity-darkening theorem -/

open Set

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- Effective potential of rigid rotation about the `x₃`-axis,
`Φ_eff(x) = Φ(x) - ½ Ω² (x₁² + x₂²)`. -/
noncomputable def starEffPotential (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Φ x - Ω ^ 2 / 2 * (x 0 ^ 2 + x 1 ^ 2)

/-- Radiative diffusion flux `F = -(4acT³ / (3κρ)) ∇T`. -/
noncomputable def starRadiativeFlux (a c : ℝ) (T κ ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(4 * a * c * T x ^ 3 / (3 * κ x * ρ x)) • gradient T x

/-- Divergence `∇·F = Σᵢ ∂Fᵢ/∂xᵢ` of a vector field on `ℝ³`. -/
noncomputable def starDivergence (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)

end

/-- **von Zeipel's theorem.** On an open region `U` of a rigidly rotating star (angular velocity
`Ω ≠ 0`), let `Φ` be `C²` with `∇·∇Φ = 4πGρ`, let hydrostatic equilibrium `∇P = -ρ ∇Φ_eff` hold,
and let the structure be barotropic: `P, ρ, T, κ` are `C²` positive functions of `Φ_eff`. Put
`f(ψ) = 4acT(ψ)³ T'(ψ) / (3κ(ψ)ρ(ψ))` and `g_eff = |∇Φ_eff|`. Then
1. `F = -f(Φ_eff) ∇Φ_eff` on `U`; on each level surface `|F|` is proportional to `g_eff`, and an
   effective temperature with `σ T_eff⁴ = |F|` satisfies `T_eff = (|f|/σ)^{1/4} g_eff^{1/4}`;
2. `∇·F = -f'(Φ_eff) g_eff² - f(Φ_eff)(4πGρ - 2Ω²)` on `U`;
3. if `∇·F = 0` on `U` (no energy sources), `4πGρ ≠ 2Ω²`, and `g_eff` is not constant on any
   level surface of `Φ_eff` in `U`, then `F = 0` on `U`: no radiative equilibrium carrying flux.

Sources: H. von Zeipel, "The radiative equilibrium of a rotating system of gaseous masses",
Mon. Not. R. Astron. Soc. 84 (1924), 665, <https://doi.org/10.1093/mnras/84.9.665>;
J.-L. Tassoul, *Theory of Rotating Stars* (Princeton University Press, 1978). -/
public theorem_wanted von_zeipel_gravity_darkening (G a c Ω σ : ℝ) (hG : 0 < G) (ha : 0 < a)
    (hc : 0 < c) (hΩ : Ω ≠ 0) (hσ : 0 < σ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U) (Φ P ρ T κ : EuclideanSpace ℝ (Fin 3) → ℝ) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hPoisson : ∀ x ∈ U, starDivergence (gradient Φ) x = 4 * Real.pi * G * ρ x)
    (Pf ρf Tf κf : ℝ → ℝ) (hPf : ContDiff ℝ 2 Pf) (hρf : ContDiff ℝ 2 ρf)
    (hTf : ContDiff ℝ 2 Tf) (hκf : ContDiff ℝ 2 κf)
    (hpos : ∀ ψ : ℝ, 0 < ρf ψ ∧ 0 < Tf ψ ∧ 0 < κf ψ)
    (hbaro : ∀ x ∈ U, P x = Pf (starEffPotential Φ Ω x) ∧ ρ x = ρf (starEffPotential Φ Ω x) ∧
      T x = Tf (starEffPotential Φ Ω x) ∧ κ x = κf (starEffPotential Φ Ω x))
    (hHydro : ∀ x ∈ U, gradient P x = -ρ x • gradient (starEffPotential Φ Ω) x) :
    let Φe := starEffPotential Φ Ω
    let F := starRadiativeFlux a c T κ ρ
    let f : ℝ → ℝ := fun ψ => 4 * a * c * Tf ψ ^ 3 * deriv Tf ψ / (3 * κf ψ * ρf ψ)
    let geff : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ‖gradient Φe x‖
    (∀ x ∈ U, F x = -f (Φe x) • gradient Φe x) ∧
    (∀ (s : ℝ) (Teff : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ x ∈ U, Φe x = s → 0 ≤ Teff x ∧ σ * Teff x ^ 4 = ‖F x‖) →
      ∀ x ∈ U, Φe x = s → ‖F x‖ = |f s| * geff x ∧
        Teff x = (|f s| / σ) ^ (1 / 4 : ℝ) * geff x ^ (1 / 4 : ℝ)) ∧
    (∀ x ∈ U, starDivergence F x =
      -deriv f (Φe x) * geff x ^ 2 - f (Φe x) * (4 * Real.pi * G * ρ x - 2 * Ω ^ 2)) ∧
    ((∀ x ∈ U, starDivergence F x = 0) → (∀ x ∈ U, 4 * Real.pi * G * ρ x ≠ 2 * Ω ^ 2) →
      (∀ x ∈ U, ∃ y ∈ U, Φe y = Φe x ∧ geff y ≠ geff x) → ∀ x ∈ U, F x = 0)

end WantedExt.Physics.CompactStars
