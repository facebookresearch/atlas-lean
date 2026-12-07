/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IrreducibleComponentsStalk

/-!
# Tests for irreducible components through a point and minimal primes of the local ring
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.IrreducibleComponentsStalk

open _root_.AlgebraicGeometry

/-- Exactly one irreducible component passes through a point whose local ring is a domain. -/
example (X : Scheme) (x : X) [IsDomain (X.presheaf.stalk x)] :
    ∃! Z, Z ∈ irreducibleComponents X ∧ x ∈ Z := by
  refine (X.exists_equiv_minimalPrimes_stalk_and_existsUnique_iff x).2.2 ?_
  rw [IsDomain.minimalPrimes_eq_singleton_bot]
  exact ⟨⊥, rfl, fun _ h => h⟩

end MathlibExtTest.AlgebraicGeometry.IrreducibleComponentsStalk
