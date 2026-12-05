/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Basic

/-!
# Distance to the integer lattice for a positive definite matrix

For a real symmetric positive definite `g × g` matrix `Y`, the norm
`‖x‖_Y = √(ᵗx Y x)` on `ℝ^g` and the distance `ψ_Y(x)` from `x` to the
integer lattice `ℤ^g`: the minimum is attained, and `ψ_Y` is continuous
and `ℤ^g`-periodic.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.IntegerLatticeDistance

/-- **The norm attached to a positive definite matrix.** For a real `g × g` matrix `Y`,
`‖x‖_Y = √(ᵗx Y x)`: the square root of the quadratic form `x ⬝ᵥ (Y *ᵥ x)`. -/
def posDefNorm (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) : ℝ :=
  Real.sqrt (dotProduct x (Matrix.mulVec Y x))

/-- **Distance to the integer lattice.** For a real `g × g` matrix `Y` and `x ∈ ℝ^g`,
`ψ_Y(x)` is the infimum of `‖x - m‖_Y` over `m ∈ ℤ^g`. -/
def integerLatticeDist (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) : ℝ :=
  ⨅ m : Fin g → ℤ, posDefNorm g Y (fun i => x i - (m i : ℝ))

/-- **Distance to the integer lattice for a positive definite matrix.** Let `g ≥ 1` and let `Y`
be a real symmetric positive definite `g × g` matrix. Then the infimum defining `ψ_Y(x)` is
attained for every `x`, `ψ_Y` is continuous, and `ψ_Y` is `ℤ^g`-periodic.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644v1, Définitions, p. 3
(published version: Math. Z. 273 (2013), 355–361, https://doi.org/10.1007/s00209-012-1008-x). -/
public theorem_wanted integerLatticeDist_attained_continuous_periodic
    (g : ℕ) (hg : 1 ≤ g) (Y : Matrix (Fin g) (Fin g) ℝ)
    (hYsymm : Y.IsSymm) (hYpos : Y.PosDef) :
    (∀ x : Fin g → ℝ, ∃ m : Fin g → ℤ,
      integerLatticeDist g Y x = posDefNorm g Y (fun i => x i - (m i : ℝ)))
    ∧ Continuous (integerLatticeDist g Y)
    ∧ ∀ k : Fin g → ℤ,
      Function.Periodic (integerLatticeDist g Y) (fun i => (k i : ℝ))

end WantedExt.AlgebraicGeometry.IntegerLatticeDistance
