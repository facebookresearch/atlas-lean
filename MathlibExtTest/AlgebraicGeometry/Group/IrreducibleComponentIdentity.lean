/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.IrreducibleComponentIdentity

/-!
# Tests for the irreducible component through the identity
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.Group.IrreducibleComponentIdentity

open _root_.AlgebraicGeometry CategoryTheory MonObj

/-- Two irreducible components through the identity coincide. -/
example {K : Type} [Field K] [IsAlgClosed K] {G : Scheme.{0}} (f : G ⟶ Spec (CommRingCat.of K))
    [GrpObj (Over.mk f)] {Z₁ Z₂ : Set G} (h₁ : Z₁ ∈ irreducibleComponents G)
    (h₂ : Z₂ ∈ irreducibleComponents G) (e₁ : η[Over.mk f].left (IsLocalRing.closedPoint K) ∈ Z₁)
    (e₂ : η[Over.mk f].left (IsLocalRing.closedPoint K) ∈ Z₂) : Z₁ = Z₂ :=
  (existsUnique_mem_irreducibleComponents_unit_mem f).unique ⟨h₁, e₁⟩ ⟨h₂, e₂⟩

end MathlibExtTest.AlgebraicGeometry.Group.IrreducibleComponentIdentity
