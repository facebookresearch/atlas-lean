/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

/-! # Marcus two-parabola model and reorganization energy -/

namespace WantedExt.Chemistry

/-- The Marcus model for electron transfer between weakly coupled diabatic donor and acceptor
states assigns equal-curvature parabolas `G_D` and `G_A` to the real solvent coordinate `q`.
The common curvature is `m * ω₀ ^ 2 > 0`, and the equilibrium positions `d_D` and `d_A`
are distinct.
Their minimum-energy difference is the standard free-energy change `ΔG₀`.

The reorganization energy `lambda` is the excess energy on the acceptor surface at the donor
equilibrium configuration, dissipated upon relaxation on the acceptor surface. It equals
`1 / 2 * m * ω₀ ^ 2 * (d_D - d_A) ^ 2`, is strictly positive, and also equals the donor-surface
energy excess at the acceptor equilibrium configuration. The driving force is `-ΔG₀`.

Source: A. Tokmakoff, *Time-Dependent Quantum Mechanics and Spectroscopy*, Chemistry LibreTexts
edition, Section 19.4 (Marcus Theory for Electron Transfer), Eqs. 19.4.2–19.4.3 and surrounding
definitions. -/
public theorem_wanted marcus_reorganizationEnergy (m ω₀ d_D d_A ΔG₀ : ℝ)
    (hcurvature : 0 < m * ω₀ ^ 2) (hdistinct : d_D ≠ d_A) :
    let G_D : ℝ → ℝ := fun q => 1 / 2 * m * ω₀ ^ 2 * (q - d_D) ^ 2
    let G_A : ℝ → ℝ := fun q => 1 / 2 * m * ω₀ ^ 2 * (q - d_A) ^ 2 + ΔG₀
    let lambda : ℝ := G_A d_D - G_A d_A
    let drivingForce : ℝ := -ΔG₀
    (∀ q : ℝ, G_D d_D ≤ G_D q ∧ G_A d_A ≤ G_A q) ∧
    G_A d_A - G_D d_D = ΔG₀ ∧
    lambda = 1 / 2 * m * ω₀ ^ 2 * (d_D - d_A) ^ 2 ∧
    0 < lambda ∧
    lambda = G_D d_A - G_D d_D ∧
    drivingForce = G_D d_D - G_A d_A

end WantedExt.Chemistry
