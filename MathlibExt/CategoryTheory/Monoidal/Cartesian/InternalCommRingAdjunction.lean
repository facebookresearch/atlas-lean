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

/-!
# Adjunctions on commutative ring objects

An adjunction between strong monoidal functors of braided Cartesian categories lifts to
commutative ring objects. Both components are the original carrier arrows. The additive and
multiplicative laws come from the native monoid transports, which preserve the identity and
composition via isomorphisms whose carrier arrows are identities.
-/

@[expose] public noncomputable section

open CategoryTheory Functor

namespace CategoryTheory.Adjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] [G.Monoidal] (q : F ⊣ G)

/-- The original unit and counit of an adjunction lift to the existing commutative-ring-object
functors, with exactly the original underlying components. -/
def mapCommRingObjAdjunction : F.mapCommRingObj ⊣ G.mapCommRingObj where
  unit :=
    { app := fun R ↦
        { hom := q.unit.app R.X
          isRingHom := by
            let uAdd := (mapAddMonIdIso.inv ≫ mapAddMonNatTrans q.unit ≫
              (mapAddMonCompIso (F := F) (G := G)).hom).app (AddMon.mk R.X)
            let uMul := (mapMonIdIso.inv ≫ mapMonNatTrans q.unit ≫
              (mapMonCompIso (F := F) (G := G)).hom).app (Mon.mk R.X)
            have hAdd : uAdd.hom = q.unit.app R.X := by
              change 𝟙 _ ≫ (q.unit.app R.X ≫ 𝟙 _) = _
              rw [Category.comp_id, Category.id_comp]
            have hMul : uMul.hom = q.unit.app R.X := by
              change 𝟙 _ ≫ (q.unit.app R.X ≫ 𝟙 _) = _
              rw [Category.comp_id, Category.id_comp]
            exact { toIsAddMonHom := hAdd ▸ uAdd.isAddMonHom_hom
                    toIsMonHom := hMul ▸ uMul.isMonHom_hom } }
      naturality := fun _ _ f ↦ CommRingObjCat.hom_ext (q.unit.naturality f.hom) }
  counit :=
    { app := fun S ↦
        { hom := q.counit.app S.X
          isRingHom := by
            let cAdd := ((mapAddMonCompIso (F := G) (G := F)).inv ≫
              mapAddMonNatTrans q.counit ≫ mapAddMonIdIso.hom).app (AddMon.mk S.X)
            let cMul := ((mapMonCompIso (F := G) (G := F)).inv ≫
              mapMonNatTrans q.counit ≫ mapMonIdIso.hom).app (Mon.mk S.X)
            have hAdd : cAdd.hom = q.counit.app S.X := by
              change 𝟙 _ ≫ (q.counit.app S.X ≫ 𝟙 _) = _
              rw [Category.comp_id, Category.id_comp]
            have hMul : cMul.hom = q.counit.app S.X := by
              change 𝟙 _ ≫ (q.counit.app S.X ≫ 𝟙 _) = _
              rw [Category.comp_id, Category.id_comp]
            exact { toIsAddMonHom := hAdd ▸ cAdd.isAddMonHom_hom
                    toIsMonHom := hMul ▸ cMul.isMonHom_hom } }
      naturality := fun _ _ f ↦ CommRingObjCat.hom_ext (q.counit.naturality f.hom) }
  left_triangle_components R := CommRingObjCat.hom_ext (q.left_triangle_components R.X)
  right_triangle_components S := CommRingObjCat.hom_ext (q.right_triangle_components S.X)

/-- The unit of the commutative-ring adjunction has the original carrier unit. -/
@[simp] theorem mapCommRingObjAdjunction_unit_hom (R : CommRingObjCat C) :
    (q.mapCommRingObjAdjunction.unit.app R).hom = q.unit.app R.X := rfl

/-- The counit of the commutative-ring adjunction has the original carrier counit. -/
@[simp] theorem mapCommRingObjAdjunction_counit_hom (S : CommRingObjCat D) :
    (q.mapCommRingObjAdjunction.counit.app S).hom = q.counit.app S.X := rfl

/-- The forward Hom-equivalence of the lifted adjunction is the original transpose on carriers. -/
@[simp] theorem mapCommRingObjAdjunction_homEquiv_hom (R : CommRingObjCat C)
    (S : CommRingObjCat D) (f : F.mapCommRingObj.obj R ⟶ S) :
    (q.mapCommRingObjAdjunction.homEquiv R S f).hom = q.homEquiv R.X S.X f.hom := rfl

/-- The inverse Hom-equivalence of the lifted adjunction is the original inverse transpose on
carriers. -/
@[simp] theorem mapCommRingObjAdjunction_homEquiv_symm_hom (R : CommRingObjCat C)
    (S : CommRingObjCat D) (f : R ⟶ G.mapCommRingObj.obj S) :
    ((q.mapCommRingObjAdjunction.homEquiv R S).symm f).hom = (q.homEquiv R.X S.X).symm f.hom := rfl

end CategoryTheory.Adjunction
