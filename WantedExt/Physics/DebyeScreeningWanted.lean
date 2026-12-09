/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.GouyChapman
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

open Asymptotics Filter Set Topology
open WantedExt.Biology.Biophysics.GouyChapmanWanted

namespace WantedExt.Physics

/-- **Debye screening near a charged plane.** Debye screening of a charged plane in a symmetric
monovalent electrolyte. The bulk number density of each ion sign is `n₀ > 0`, the charge magnitude
is `qₑ > 0`, the temperature and Boltzmann constant are positive, and `ε > 0` is the absolute
solvent permittivity. The plane at zero has arbitrary surface charge `σ`; the electrolyte occupies
`x ≥ 0`, while `x < 0` is field-free. The model imposes Gauss's boundary condition
`-φ'(0⁺) = σ / ε` on the electrostatic potential `φ`.

The nonlinear Poisson–Boltzmann equation is `φ'' = rhs φ`, with the exponential RHS below,
equivalently `2 qₑ n₀ / ε * sinh(qₑ φ / (k T))`. Its expansion is `φ / D² + O(φ³)` as the scalar
potential tends to zero, where `D` is the prerequisite's Debye length. Every C² solution of the
linearized equation on the half-line is `A exp(-x/D) + B exp(x/D)`, bounded exactly when `B = 0`. On
`x ≥ 0`, the unique bounded solution with this boundary condition is `φ(x) = (σ D / ε) exp(-x/D)`,
and its electric field is `E(x) = -φ'(x) = (σ / ε) exp(-x/D)`. Both tend to zero as `x → +∞`.
Derivatives are taken within the half-line, so the derivative at zero is the right derivative.

These are exact statements about the linearized model. The qualitative small-potential
condition `|qₑ φ| ≪ k T` motivates the approximation; no numerical cutoff is asserted.

The cited source gives the first-order equation and decaying profile with the vacuum permittivity
as coefficient. It does not prove the cubic remainder estimate stated here; this model allows any
positive constant solvent permittivity.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 7-4, Eqs. (7.30)–(7.39),
https://www.feynmanlectures.caltech.edu/II_07.html. -/
public theorem_wanted debye_screening {n₀ qₑ T k ε σ : ℝ}
    (hn₀ : 0 < n₀) (hqₑ : 0 < qₑ) (hT : 0 < T) (hk : 0 < k) (hε : 0 < ε) :
    let D := debye qₑ ε k T n₀
    let rhs : ℝ → ℝ := fun v =>
      -(qₑ * n₀ / ε) * (Real.exp (-qₑ * v / (k * T)) - Real.exp (qₑ * v / (k * T)))
    let Sol : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun φ φ' =>
      ContDiffOn ℝ 2 φ (Ici 0) ∧
        (∀ x ≥ 0, HasDerivWithinAt φ (φ' x) (Ici 0) x) ∧
        (∀ x ≥ 0, HasDerivWithinAt φ' (φ x / D ^ 2) (Ici 0) x)
    let Bounded : (ℝ → ℝ) → Prop := fun φ => ∃ M : ℝ, ∀ x ≥ 0, |φ x| ≤ M
    let profile : ℝ → ℝ → ℝ → ℝ := fun A B x =>
      A * Real.exp (-x / D) + B * Real.exp (x / D)
    let potential : ℝ → ℝ := fun x => σ * D / ε * Real.exp (-x / D)
    let field : ℝ → ℝ := fun x => σ / ε * Real.exp (-x / D)
    let BVP : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun φ φ' =>
      Sol φ φ' ∧ Bounded φ ∧ -φ' 0 = σ / ε
    (0 < D ∧ D ^ 2 = ε * k * T / (2 * n₀ * qₑ ^ 2)) ∧
    (∀ v : ℝ, rhs v = 2 * qₑ * n₀ / ε * Real.sinh (qₑ * v / (k * T))) ∧
    ((fun v : ℝ => rhs v - v / D ^ 2) =O[𝓝 0] fun v : ℝ => v ^ 3) ∧
    (∀ φ : ℝ → ℝ, (∃ φ', Sol φ φ') ↔ ∃ A B : ℝ, EqOn φ (profile A B) (Ici 0)) ∧
    (∀ A B : ℝ, Bounded (profile A B) ↔ B = 0) ∧
    BVP potential (fun x => -field x) ∧
    (∀ φ φ' : ℝ → ℝ, BVP φ φ' →
      EqOn φ potential (Ici 0) ∧ EqOn (fun x => -φ' x) field (Ici 0)) ∧
    Tendsto potential atTop (𝓝 0) ∧ Tendsto field atTop (𝓝 0)

end WantedExt.Physics
