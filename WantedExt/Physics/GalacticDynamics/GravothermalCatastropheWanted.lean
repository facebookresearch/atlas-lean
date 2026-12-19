/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Antonov's gravothermal catastrophe -/

open Set

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- Regular solution of the isothermal Emden equation
`ξ⁻² d/dξ (ξ² dψ/dξ) = e^{-ψ}`, `ψ(0) = ψ'(0) = 0`: `ψ` is differentiable on `[0, ∞)` with
`ψ 0 = 0`, `ψ' 0 = 0`, `ξ ↦ ξ² ψ'(ξ)` differentiable on `(0, ∞)`, and
`(ξ² ψ')' = ξ² e^{-ψ}` for `ξ > 0`. -/
def galIsEmdenSolution (ψ : ℝ → ℝ) : Prop :=
  (∀ ξ, 0 ≤ ξ → DifferentiableAt ℝ ψ ξ) ∧ ψ 0 = 0 ∧ deriv ψ 0 = 0 ∧
  ∀ ξ, 0 < ξ → HasDerivAt (fun s => s ^ 2 * deriv ψ s) (ξ ^ 2 * Real.exp (-ψ ξ)) ξ

/-- Homology invariant `v(ξ) = ξ ψ'(ξ)` (the dimensionless inverse temperature at the wall). -/
noncomputable def galHomologyV (ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ξ * deriv ψ ξ

/-- Homology invariant `u(ξ) = ξ e^{-ψ(ξ)} / ψ'(ξ)`. -/
noncomputable def galHomologyU (ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ξ * Real.exp (-ψ ξ) / deriv ψ ξ

/-- Dimensionless energy `λ = -r_e E/(GM²) = (3/2 - u_e)/v_e` of the isothermal sphere bounded by
a wall at `ξ_e`. -/
noncomputable def galGravothermalEnergy (ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (3 / 2 - galHomologyU ψ ξ) / galHomologyV ψ ξ

/-- Density contrast `𝒟 = ρ₀ / ρ(ξ_e) = e^{ψ(ξ_e)}` between center and wall. -/
noncomputable def galDensityContrast (ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (ψ ξ)

end

/-- **Antonov's gravothermal catastrophe (Emden equilibrium sequence).** The isothermal Emden
equation has a unique regular solution `ψ`. Isothermal spheres bounded by a wall at `ξ_e` have
dimensionless energy `λ(ξ_e) = (3/2 - u_e)/v_e` and density contrast `𝒟 = e^{ψ(ξ_e)}`. Along the
sequence `λ` increases strictly up to its global maximum `λ_max ≈ 0.335`, attained at `𝒟 ≈ 709`,
and the dimensionless inverse temperature `v_e` increases up to its global maximum at `𝒟 ≈ 32.1`.

The entropy-extremum and thermodynamic-stability statements (parts 1–3 of the page, including
loss of entropy maximality above `𝒟 ≈ 709`) are not stated here.

Sources: V. A. Antonov, Vestnik Leningrad. Univ. 7 (1962), 135, English translation in IAU
Symposium 113 (1985), <https://doi.org/10.1017/S007418090014776X>; D. Lynden-Bell and R. Wood,
"The gravo-thermal catastrophe in isothermal spheres and the onset of red-giant structure for
stellar systems", Mon. Not. R. Astron. Soc. 138 (1968), 495–525,
<https://doi.org/10.1093/mnras/138.4.495>; J. Binney and S. Tremaine, *Galactic Dynamics*,
2nd ed. (Princeton University Press, 2008), Section 7.3. -/
public theorem_wanted antonov_gravothermal_catastrophe :
    (∃ ψ : ℝ → ℝ, galIsEmdenSolution ψ ∧
      ∀ ψ' : ℝ → ℝ, galIsEmdenSolution ψ' → ∀ ξ, 0 ≤ ξ → ψ' ξ = ψ ξ) ∧
    ∀ ψ : ℝ → ℝ, galIsEmdenSolution ψ →
      StrictMonoOn ψ (Ici 0) ∧
      (∃ ξmax : ℝ, 0 < ξmax ∧ StrictMonoOn (galGravothermalEnergy ψ) (Ioc 0 ξmax) ∧
        (∀ ξ, 0 < ξ → galGravothermalEnergy ψ ξ ≤ galGravothermalEnergy ψ ξmax) ∧
        |galGravothermalEnergy ψ ξmax - 0.335| < 0.0005 ∧
        |galDensityContrast ψ ξmax - 709| < 1) ∧
      ∃ ξT : ℝ, 0 < ξT ∧ StrictMonoOn (galHomologyV ψ) (Ioc 0 ξT) ∧
        (∀ ξ, 0 < ξ → galHomologyV ψ ξ ≤ galHomologyV ψ ξT) ∧
        |galDensityContrast ψ ξT - 32.1| < 0.1

end WantedExt.Physics.GalacticDynamics
