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

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctor

/-! Fully faithful transport of internal rings recovers a ring morphism by taking its
original carrier preimage. The additive and multiplicative monoid transports certify its laws.
No commutativity of the rings is needed. -/

@[expose] public section

namespace CategoryTheory.Functor.FullyFaithful

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} [F.Monoidal] (hF : F.FullyFaithful)

/-- Full faithfulness of the original ring-object transport, taking preimages on carriers. -/
def mapRingObj : F.mapRingObj.FullyFaithful where
  preimage {R S} f :=
    let fAdd : F.mapAddMon.obj (.mk R.X) ⟶ F.mapAddMon.obj (.mk S.X) :=
      { hom := f.hom, isAddMonHom_hom := f.isRingHom.toIsAddMonHom }
    let fMul : F.mapMon.obj (.mk R.X) ⟶ F.mapMon.obj (.mk S.X) :=
      { hom := f.hom, isMonHom_hom := f.isRingHom.toIsMonHom }
    { hom := hF.preimage f.hom
      isRingHom :=
        { toIsAddMonHom := (hF.mapAddMon.preimage fAdd).isAddMonHom_hom
          toIsMonHom := (hF.mapMon.preimage fMul).isMonHom_hom } }
  map_preimage f := RingObjCat.hom_ext (hF.map_preimage f.hom)
  preimage_map f := RingObjCat.hom_ext (hF.preimage_map f.hom)

/-- The preimage of a transported ring morphism has the given underlying preimage as carrier. -/
@[simp] theorem mapRingObj_preimage_hom {R S : RingObjCat C}
    (f : F.mapRingObj.obj R ⟶ F.mapRingObj.obj S) :
    (hF.mapRingObj.preimage f).hom = hF.preimage f.hom := rfl

end CategoryTheory.Functor.FullyFaithful
