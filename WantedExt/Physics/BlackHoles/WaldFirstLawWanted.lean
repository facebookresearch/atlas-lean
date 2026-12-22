/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import WantedExt.Physics.BlackHoles.SmarrFormulaWanted

/-! # The first law of black hole mechanics and Wald's Noether-charge entropy

A Lagrangian built from the metric and the Riemann tensor, with no derivatives of curvature, is a
function `L G Rm` of the metric matrix `G` and of the covariant Riemann components
`Rm a b c d = R_{abcd}`, regarded as an independent variable.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The curvature derivative `E_R^{abcd} = ∂L/∂R_{abcd}` of a Lagrangian `L(G, Rm)`, the
derivative of `Rm ↦ L G Rm` at `Rm` in the direction of the unit tensor at `(a, b, c, d)`. -/
def bhCurvatureDerivative
    (L : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b c d : Fin 4) : ℝ :=
  fderiv ℝ (fun Rm' => L G Rm') Rm
    (fun a' b' c' d' => if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then 1 else 0)

/-- The Wald entropy density `s = -2π E_R^{abcd} ε_{ab} ε_{cd}` of a Lagrangian `L` at a point of
a horizon cross-section with binormal `ε` (normalized by `ε_{ab} ε^{ab} = -2`); the Wald entropy
is `S = ∮ s dA`. -/
def bhWaldEntropyDensity
    (L : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ε : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -2 * π * ∑ a, ∑ b, ∑ c, ∑ d, bhCurvatureDerivative L G Rm a b c d * ε a b * ε c d

/-- The Einstein–Hilbert Lagrangian density `L = R / (16π) = gᵃᶜ gᵇᵈ R_{abcd} / (16π)`. -/
def bhEinsteinHilbertLagrangian (G : Matrix (Fin 4) (Fin 4) ℝ)
    (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / (16 * π)) * ∑ a, ∑ b, ∑ c, ∑ d, G⁻¹ a c * G⁻¹ b d * Rm a b c d

/-- **First law of black hole mechanics and Wald's entropy (Bardeen–Carter–Hawking 1973;
Wald 1993).** In a diffeomorphism-invariant theory with Lagrangian `L(g, Riem)`, the
Noether-charge entropy of a bifurcate Killing horizon is
`S = 2π ∮_𝓑 Q[ξ/κ] = -2π ∮_𝓑 E_R^{abcd} ε_{ab} ε_{cd} dA`, and perturbations obey
`δM - Ω_H δJ = (κ/2π) δS`. This module states the two ingredients that specialize the law to
Einstein–Maxwell theory:
* for the Einstein–Hilbert Lagrangian `R/(16π)`, at every point with Lorentzian metric `G`, every
  curvature value `Rm` and every binormal `ε` (antisymmetric with `ε_{ab} ε^{ab} = -2`), the Wald
  entropy density is `1/4`; hence `S = A/4`;
* along every differentiable one-parameter family `s ↦ (M, a, Q)(s)` of subextremal Kerr–Newman
  black holes (`M > 0`, `a² + Q² < M²`), the Bardeen–Carter–Hawking first law
  `δM = (κ/8π) δA + Ω_H δJ + Φ_H δQ` holds, with `J = aM` and the horizon area, angular velocity,
  surface gravity and electrostatic potential of `SmarrFormulaWanted` (identified there with the
  geometric quantities of the metric), i.e. `δM - Ω_H δJ - Φ_H δQ = (κ/2π) δ(A/4)`.
The covariant phase space statement for arbitrary linearized solutions of a general
diffeomorphism-covariant theory is not part of this module.

Sources: J. M. Bardeen, B. Carter and S. W. Hawking, The four laws of black hole mechanics,
Comm. Math. Phys. 31 (1973), 161–170; R. M. Wald, Black hole entropy is the Noether charge,
Phys. Rev. D 48 (1993), R3427–R3431; V. Iyer and R. M. Wald, Some properties of the Noether
charge and a proposal for dynamical black hole entropy, Phys. Rev. D 50 (1994), 846–864. -/
public theorem_wanted wald_first_law_noether_charge_entropy :
    (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (Rm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (ε : Matrix (Fin 4) (Fin 4) ℝ), bhIsLorentzianMatrix G → εᵀ = -ε →
      ∑ a, ∑ b, ∑ c, ∑ d, G⁻¹ a c * G⁻¹ b d * ε a b * ε c d = -2 →
      bhWaldEntropyDensity bhEinsteinHilbertLagrangian G Rm ε = 1 / 4) ∧
    ∀ (Mf af Qf : ℝ → ℝ) (s : ℝ), DifferentiableAt ℝ Mf s → DifferentiableAt ℝ af s →
      DifferentiableAt ℝ Qf s → 0 < Mf s → af s ^ 2 + Qf s ^ 2 < Mf s ^ 2 →
      deriv Mf s =
        bhKNSurfaceGravity (Mf s) (af s) (Qf s) / (8 * π) *
            deriv (fun u => bhKNArea (Mf u) (af u) (Qf u)) s +
          bhKNAngularVelocity (Mf s) (af s) (Qf s) * deriv (fun u => af u * Mf u) s +
          bhKNElectricPotential (Mf s) (af s) (Qf s) * deriv Qf s

end WantedExt.Physics.BlackHoles
