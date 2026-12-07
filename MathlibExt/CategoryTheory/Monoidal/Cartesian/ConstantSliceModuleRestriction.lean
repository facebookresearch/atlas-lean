/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ConstantSliceModuleBaseChange

/-! # Pullback and restriction of constant scalar rings -/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModObj ModuleObj

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [HasPullbacks C]

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

local instance (X : C) : (Over.star X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

/-- Pullback commutes with restriction along a map of constant scalar rings. The module
comparison has identity carrier and uses the actual pulled-back scalar map. The scalar square
identifies that map with the original constant scalar map over the new base through the two
canonical scalar isomorphisms. -/
def constantModulePullbackRestrictIso {X Y : C} (f : X ⟶ Y) {R S : CommRingObjCat C}
    (α : R ⟶ S) (M : ModuleObjCat S.X) :
    let P := Over.pullback f
    let KY := (Over.star Y).mapCommRingObj
    let KX := (Over.star X).mapCommRingObj
    let RY := KY.obj R
    let SY := KY.obj S
    let rY := (CommRingObjCat.forget₂RingObjCat (Over Y)).obj RY
    let sY := (CommRingObjCat.forget₂RingObjCat (Over Y)).obj SY
    let s := (CommRingObjCat.forget₂RingObjCat C).obj S
    let MY : ModuleObjCat SY.X := ((Over.star Y).mapModuleObj s).obj M
    let αY := KY.map α
    let αP := P.mapCommRingObj.map αY
    let MR := (ModuleObjCat.restrictScalars α.hom).obj M
    let ρR := (constantModulePullbackIso f R MR).1
    let ρS := (constantModulePullbackIso f S M).1
    let L := (P.mapModuleObj rY).obj ((ModuleObjCat.restrictScalars αY.hom).obj MY)
    let N := (ModuleObjCat.restrictScalars αP.hom).obj ((P.mapModuleObj sY).obj MY)
    { e : L ≅ N // e.hom.hom = 𝟙 L.X ∧ αP ≫ ρS.hom = ρR.hom ≫ KX.map α } := by
  let P := Over.pullback f
  let KY := (Over.star Y).mapCommRingObj
  let RY := KY.obj R
  let SY := KY.obj S
  let rY := (CommRingObjCat.forget₂RingObjCat (Over Y)).obj RY
  let sY := (CommRingObjCat.forget₂RingObjCat (Over Y)).obj SY
  let s := (CommRingObjCat.forget₂RingObjCat C).obj S
  let MY : ModuleObjCat SY.X := ((Over.star Y).mapModuleObj s).obj M
  let αY := KY.map α
  let αP := P.mapCommRingObj.map αY
  let L : ModuleObjCat (P.mapCommRingObj.obj RY).X :=
    (P.mapModuleObj rY).obj ((ModuleObjCat.restrictScalars αY.hom).obj MY)
  let N : ModuleObjCat (P.mapCommRingObj.obj RY).X :=
    (ModuleObjCat.restrictScalars αP.hom).obj ((P.mapModuleObj sY).obj MY)
  have linear : IsModuleObjHom (P.mapCommRingObj.obj RY).X (M := L.X) (N := N.X) (𝟙 L.X) := by
    refine { toIsAddMonHom := ⟨?_, ?_⟩, toIsModHom := ⟨?_⟩ }
    · change ζ[L.X] ≫ 𝟙 L.X = ζ[L.X]
      exact Category.comp_id _
    · change σ[L.X] ≫ 𝟙 L.X = (𝟙 L.X ⊗ₘ 𝟙 L.X) ≫ σ[L.X]
      simp
    · let action : SY.X ⊗ MY.X ⟶ MY.X := γ[SY.X,MY.X]
      let scalar : RY.X ⟶ SY.X := αY.hom
      change (Functor.LaxMonoidal.μ P RY.X MY.X ≫
          P.map ((scalar ▷ MY.X) ≫ action)) ≫ 𝟙 (P.obj MY.X) =
        (P.obj RY.X ◁ 𝟙 (P.obj MY.X)) ≫ (P.map scalar ▷ P.obj MY.X) ≫
          Functor.LaxMonoidal.μ P SY.X MY.X ≫ P.map action
      simp only [Category.comp_id, whiskerLeft_id, Category.id_comp, Functor.map_comp]
      rw [Functor.LaxMonoidal.μ_natural_left_assoc]
  refine ⟨ModuleObjCat.isoOfCarrier (M := L) (N := N) (Iso.refl L.X) (linear := linear), rfl, ?_⟩
  apply CommRingObjCat.hom_ext
  exact (starPullbackIsoStar f).hom.naturality α.hom

end CategoryTheory.Over
