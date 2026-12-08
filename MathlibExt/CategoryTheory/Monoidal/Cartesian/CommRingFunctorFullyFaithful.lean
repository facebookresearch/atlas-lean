/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctorFullyFaithful

/-! Full faithfulness for commutative ring objects follows from full faithfulness for ordinary
ring objects: the inclusion of commutative ring objects changes no ring morphism. -/

@[expose] public section

namespace CategoryTheory.Functor.FullyFaithful

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} [F.Monoidal] (hF : F.FullyFaithful)

/-- The original commutative ring-object transport is fully faithful. Its preimage is the
ordinary ring preimage, regarded again as a commutative ring morphism. -/
def mapCommRingObj : F.mapCommRingObj.FullyFaithful where
  preimage {R S} f :=
    (CommRingObjCat.fullyFaithfulForget₂RingObjCat C).preimage (X := R) (Y := S)
      (hF.mapRingObj.preimage ((CommRingObjCat.forget₂RingObjCat D).map f))
  map_preimage f := CommRingObjCat.hom_ext (hF.map_preimage f.hom)
  preimage_map f := CommRingObjCat.hom_ext (hF.preimage_map f.hom)

/-- The commutative ring preimage has exactly the given carrier preimage as its arrow. -/
@[simp] theorem mapCommRingObj_preimage_hom {R S : CommRingObjCat C}
    (f : F.mapCommRingObj.obj R ⟶ F.mapCommRingObj.obj S) :
    (hF.mapCommRingObj.preimage f).hom = hF.preimage f.hom := rfl

end CategoryTheory.Functor.FullyFaithful
