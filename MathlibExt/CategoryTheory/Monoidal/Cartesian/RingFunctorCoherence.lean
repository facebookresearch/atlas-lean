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

/-! The identity and composition comparisons for internal ring transport have identity
carrier arrows. Their additive and multiplicative laws are the corresponding monoid
comparisons, separately in each direction. -/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Transport by the identity functor is naturally isomorphic to the identity on ring objects,
with both components the carrier identity. -/
def mapRingObjIdIso : (𝟭 C).mapRingObj ≅ 𝟭 (RingObjCat C) :=
  NatIso.ofComponents (fun R ↦ {
    hom :=
      { hom := 𝟙 R.X
        isRingHom :=
          { toIsAddMonHom := ((mapAddMonIdIso (C := C)).hom.app (.mk R.X)).isAddMonHom_hom
            toIsMonHom := ((mapMonIdIso (C := C)).hom.app (.mk R.X)).isMonHom_hom } }
    inv :=
      { hom := 𝟙 R.X
        isRingHom :=
          { toIsAddMonHom := ((mapAddMonIdIso (C := C)).inv.app (.mk R.X)).isAddMonHom_hom
            toIsMonHom := ((mapMonIdIso (C := C)).inv.app (.mk R.X)).isMonHom_hom } }
    hom_inv_id := RingObjCat.hom_ext (Category.id_comp _)
    inv_hom_id := RingObjCat.hom_ext (Category.id_comp _) }) (fun f ↦
      RingObjCat.hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))

/-- The forward component of the identity comparison is the original carrier identity. -/
@[simp] theorem mapRingObjIdIso_hom_app_hom (R : RingObjCat C) :
    ((mapRingObjIdIso (C := C)).hom.app R).hom = 𝟙 R.X := rfl

/-- The inverse component of the identity comparison is the original carrier identity. -/
@[simp] theorem mapRingObjIdIso_inv_app_hom (R : RingObjCat C) :
    ((mapRingObjIdIso (C := C)).inv.app R).hom = 𝟙 R.X := rfl

variable {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [CartesianMonoidalCategory E] [BraidedCategory E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal]

/-- Transport by the composite is naturally isomorphic to successive transport on ring objects,
with both components the identity on the common carrier. -/
def mapRingObjCompIso : (F ⋙ G).mapRingObj ≅ F.mapRingObj ⋙ G.mapRingObj :=
  NatIso.ofComponents (fun R ↦ {
    hom :=
      { hom := 𝟙 (G.obj (F.obj R.X))
        isRingHom :=
          { toIsAddMonHom :=
              ((mapAddMonCompIso (F := F) (G := G)).hom.app (.mk R.X)).isAddMonHom_hom
            toIsMonHom := ((mapMonCompIso (F := F) (G := G)).hom.app (.mk R.X)).isMonHom_hom } }
    inv :=
      { hom := 𝟙 (G.obj (F.obj R.X))
        isRingHom :=
          { toIsAddMonHom :=
              ((mapAddMonCompIso (F := F) (G := G)).inv.app (.mk R.X)).isAddMonHom_hom
            toIsMonHom := ((mapMonCompIso (F := F) (G := G)).inv.app (.mk R.X)).isMonHom_hom } }
    hom_inv_id := RingObjCat.hom_ext (Category.id_comp _)
    inv_hom_id := RingObjCat.hom_ext (Category.id_comp _) }) (fun f ↦
      RingObjCat.hom_ext ((Category.comp_id (G.map (F.map f.hom))).trans
        (Category.id_comp (G.map (F.map f.hom))).symm))

/-- The forward composition comparison is the identity on `G.obj (F.obj R.X)`. -/
@[simp] theorem mapRingObjCompIso_hom_app_hom (R : RingObjCat C) :
    ((mapRingObjCompIso F G).hom.app R).hom = 𝟙 (G.obj (F.obj R.X)) := rfl

/-- The inverse composition comparison is the identity on `G.obj (F.obj R.X)`. -/
@[simp] theorem mapRingObjCompIso_inv_app_hom (R : RingObjCat C) :
    ((mapRingObjCompIso F G).inv.app R).hom = 𝟙 (G.obj (F.obj R.X)) := rfl

end CategoryTheory.Functor
