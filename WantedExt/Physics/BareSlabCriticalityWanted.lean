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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # One-group criticality of a bare slab reactor -/

open Set

namespace WantedExt.Physics

open Real

/-- Consider a homogeneous slab reactor occupying `-a / 2 ≤ x ≤ a / 2`, with `a > 0`, infinite in
the other two directions, in steady one-group neutron diffusion with diffusion coefficient `D > 0`,
macroscopic absorption cross-section `Σₐ`, written `sa > 0`, and infinite-medium multiplication
factor `k∞ > 0`. A *flux* is a function `φ`, continuous on `[-a / 2, a / 2]` and twice continuously
differentiable on `(-a / 2, a / 2)`, that satisfies
`D * φ'' x - sa * φ x + kinf * sa * φ x = 0` on the open slab and the zero-flux boundary conditions
`φ (-a / 2) = φ (a / 2) = 0`, with the extrapolation distance neglected, and that is nonnegative on
the slab and not identically zero on it. With the diffusion area `L² = D / sa` and the geometric
buckling `B = π / a`:

1. a flux exists if and only if `kinf = 1 + L² * B²`, i.e. the material buckling `(kinf - 1) / L²`
   equals the geometric buckling `B²`;
2. every flux is `φ x = A * cos (π * x / a)` on the slab, for some `A > 0`;
3. if `kinf = 1 + L² * B²`, every `A > 0` gives a flux `x ↦ A * cos (π * x / a)`, so the
   amplitude, and hence the power level, is not determined by the equation.

The criticality condition is an eigenvalue identity for an idealized model; it is no statement
about operating limits or safety.

Source: M. Ragheb, [*One Group Reactor Theory*][ragheb], lecture notes for NPRE 402 / ME 405,
University of Illinois (2019), Sections 4, 5 and 7.

[ragheb]: https://mragheb.com/NPRE%20402%20ME%20405%20Nuclear%20Power%20Engineering/One%20Group%20Reactor%20Theory.pdf -/
public theorem_wanted bareSlab_criticality {a D sa kinf : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hsa : 0 < sa) (hk : 0 < kinf) :
    let IsFlux : (ℝ → ℝ) → Prop := fun φ =>
      ContinuousOn φ (Icc (-a / 2) (a / 2)) ∧ ContDiffOn ℝ 2 φ (Ioo (-a / 2) (a / 2)) ∧
        (∀ x ∈ Ioo (-a / 2) (a / 2),
          D * deriv (deriv φ) x - sa * φ x + kinf * sa * φ x = 0) ∧
        φ (-a / 2) = 0 ∧ φ (a / 2) = 0 ∧ (∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ φ x) ∧
        ∃ x ∈ Icc (-a / 2) (a / 2), φ x ≠ 0
    ((∃ φ, IsFlux φ) ↔ kinf = 1 + D / sa * (π / a) ^ 2) ∧
    (∀ φ, IsFlux φ → ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-a / 2) (a / 2), φ x = A * cos (π * x / a)) ∧
    (kinf = 1 + D / sa * (π / a) ^ 2 → ∀ A : ℝ, 0 < A → IsFlux (fun x => A * cos (π * x / a)))

end WantedExt.Physics
