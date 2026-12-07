/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SpecialFibre

/-! Tests for `MathlibExt.AlgebraicGeometry.SpecialFibre`. -/

open AlgebraicGeometry CategoryTheory Limits

namespace SpecialFibreTest

#check @AlgebraicGeometry.isClosedImmersion_specMap_residue
#check @AlgebraicGeometry.range_specMap_residue
#check @AlgebraicGeometry.range_pullback_fst_specMap_residue
#check @AlgebraicGeometry.range_pullback_fst_specMap_residue_eq_compl

/-- The projection from the special fibre of any scheme over a local ring is a closed immersion,
by instance search. -/
example (R : Type) [CommRing R] [IsLocalRing R] {X : Scheme} (f : X ⟶ Spec (CommRingCat.of R)) :
    IsClosedImmersion (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :=
  inferInstance

/-- Over a discrete valuation ring, every point lies over the generic point or in the special
fibre. -/
example (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of R)) (x : X) :
    f x = genericPoint (Spec (CommRingCat.of R)) ∨
      x ∈ Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
  rw [range_pullback_fst_specMap_residue_eq_compl]
  exact em _

end SpecialFibreTest
