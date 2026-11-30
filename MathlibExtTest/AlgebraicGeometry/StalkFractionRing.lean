/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StalkFractionRing

/-!
# Tests for the stalk at the generic point of an irreducible component
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.StalkFractionRing

open CategoryTheory _root_.AlgebraicGeometry

universe u

/-- The stalk at the generic point of an irreducible component through `η` is the fraction field of
the stalk at `η`, when the latter is a domain. -/
example {X : Scheme.{u}} {ξ η : X} (h : ξ ⤳ η) (hξ : closure {ξ} ∈ irreducibleComponents X)
    [IsDomain (X.presheaf.stalk η)] :
    letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsFractionRing (X.presheaf.stalk η) (X.presheaf.stalk ξ) :=
  isFractionRing_stalk_of_closure_mem_irreducibleComponents h hξ

end MathlibExtTest.AlgebraicGeometry.StalkFractionRing
