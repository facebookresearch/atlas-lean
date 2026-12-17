/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PetrovGalerkin
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Projection methods for linear systems

For a real `n × n` system `A x = b`, a starting vector `x₀` and two subspaces `K` and `L` of `ℝⁿ`
of the same dimension, a projection method onto `K` orthogonally to `L` seeks `x̃ ∈ x₀ + K` with
`b - A x̃ ⊥ L`, the Petrov–Galerkin conditions `Matrix.IsPetrovGalerkinApproximation`. It is
orthogonal when `L = K` and oblique otherwise. The reduced system `Wᵀ A V y = Wᵀ r₀` and the
formula for the approximate solution are `Matrix.petrovGalerkin_iff_exists` and
`Matrix.petrovGalerkin_iff_eq_of_isUnit_det`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

/-- **Projection method.** The data of a projection method onto `K` orthogonally to `L` for a real
`n × n` system `A x = b` with starting vector `x₀`, where `K` and `L` are subspaces of `ℝⁿ` of the
same dimension.

Source: [Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition (§5.1.1, p. 134)]
[saad2003iterative]. -/
structure ProjectionMethod (n : ℕ) where
  /-- The matrix of the system. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- The right-hand side of the system. -/
  b : Fin n → ℝ
  /-- The starting vector. -/
  x₀ : Fin n → ℝ
  /-- The search subspace. -/
  K : Submodule ℝ (Fin n → ℝ)
  /-- The constraint subspace. -/
  L : Submodule ℝ (Fin n → ℝ)
  finrank_eq : Module.finrank ℝ K = Module.finrank ℝ L

namespace ProjectionMethod

variable {n : ℕ} (P : ProjectionMethod n)

/-- `x̃` is an **approximate solution** of a projection method when it satisfies the
Petrov–Galerkin conditions: `x̃ ∈ x₀ + K` and `b - A x̃` is orthogonal to `L`.

Source: [Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition (§5.1.1,
(5.3)–(5.6), p. 134)][saad2003iterative]. -/
def IsApproximation (x : Fin n → ℝ) : Prop :=
  P.A.IsPetrovGalerkinApproximation P.b P.x₀ P.K P.L x

/-- A projection method is **orthogonal** when `L = K`, in which case the Petrov–Galerkin
conditions are the Galerkin conditions.

Source: [Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition (§5.1, p. 133, and
§5.1.1, p. 135)][saad2003iterative]. -/
def IsOrthogonal : Prop :=
  P.L = P.K

/-- A projection method is **oblique** when `L ≠ K`.

Source: [Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition (§5.1, p. 133)]
[saad2003iterative]. -/
def IsOblique : Prop :=
  P.L ≠ P.K

end ProjectionMethod

end MathlibExt.Analysis.Numerical
