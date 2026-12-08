/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Quaternion

/-!
# Left ideals and right orders of lattices in a rational quaternion algebra

For `ℤ`-submodules of a rational quaternion algebra `ℍ[ℚ,a,b]`: the predicate that a lattice
is a (fractional) left ideal of another, and the right order `{x | I * x ⊆ I}` of a lattice.
-/

@[expose] public section

open scoped Quaternion

namespace QuaternionAlgebra

variable {a b : ℚ}

/-- `I` is a (fractional) left ideal of `Λ`: a full `ℤ`-lattice in `ℍ[ℚ,a,b]` (finitely
generated and spanning the algebra over `ℚ`) with `Λ * I ⊆ I`. It need not be contained in
`Λ`; an integral left ideal also has `I ⊆ Λ`. -/
def IsLeftIdeal (Λ I : Submodule ℤ ℍ[ℚ,a,b]) : Prop :=
  I.FG ∧ Submodule.span ℚ (I : Set ℍ[ℚ,a,b]) = ⊤ ∧ Λ * I ≤ I

/-- The right order `{x | I * x ⊆ I}` of a `ℤ`-submodule `I` of `ℍ[ℚ,a,b]`: its right
stabilizer, which for an arbitrary submodule need not be an order. -/
def rightOrder (I : Submodule ℤ ℍ[ℚ,a,b]) : Submodule ℤ ℍ[ℚ,a,b] :=
  ⨅ y ∈ I, I.comap (LinearMap.mulLeft ℤ y)

/-- `x` lies in the right order of `I` exactly when `y * x ∈ I` for every `y ∈ I`. -/
theorem mem_rightOrder {I : Submodule ℤ ℍ[ℚ,a,b]} {x : ℍ[ℚ,a,b]} :
    x ∈ rightOrder I ↔ ∀ y ∈ I, y * x ∈ I := by
  simp [rightOrder, Submodule.mem_iInf]

end QuaternionAlgebra
