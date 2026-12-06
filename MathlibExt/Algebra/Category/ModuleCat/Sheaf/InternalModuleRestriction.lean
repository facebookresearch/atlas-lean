/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleEquivalence
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRestriction

/-!
# Restriction of scalars for internal sheaf modules

The equivalence between internal modules over the internal ring of a commutative-ring-valued
sheaf and ordinary sheaves of modules commutes with restriction along a map of coefficient
sheaves. Both routes keep the carrier and change the action by the same sectionwise ring map.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe v u w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

attribute [local instance] CommRingObj.ofSheaf

/-- Forget commutativity of a sheaf of rings, with the original component ring maps.
The object assignment is `underlyingRingSheaf J`. -/
def underlyingRingSheafFunctor : Sheaf J CommRingCat.{w} ⥤ Sheaf J RingCat.{w} where
  obj := underlyingRingSheaf J
  map f := ⟨Functor.whiskerRight f.hom (forget₂ CommRingCat RingCat)⟩
  map_id _ := ObjectProperty.hom_ext _ (by ext U x; rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (by ext U x; rfl)

variable {R S T : Sheaf J CommRingCat.{w}}

/-- Restrict internal modules along the internal ring map obtained by applying
`CommRingObj.ringSheafToInternal J` to a morphism `f : R ⟶ S`. -/
def restrictScalarsOfSheafHom (f : R ⟶ S) :
    ModuleObjCat (CommRingObj.sheafCarrier J S) ⥤ ModuleObjCat (CommRingObj.sheafCarrier J R) :=
  let G := CommRingObj.ringSheafToInternal J
  let g := G.map f
  @ModuleObjCat.restrictScalars (Sheaf J (Type w)) _ _ _ (G.obj R).X (G.obj S).X
    (G.obj R).commRingObj.toRingObj (G.obj S).commRingObj.toRingObj g.hom g.isRingHom

/-- The action of a section `r` on the restricted internal module is the original action of
the image of `r` under the component ring map of `f`. -/
theorem restrictScalarsOfSheafHom_smul_app (f : R ⟶ S)
    (M : ModuleObjCat (CommRingObj.sheafCarrier J S)) (U : Cᵒᵖ)
    (r : R.obj.obj U) (m : M.X.obj.obj U) :
    ((restrictScalarsOfSheafHom J f).obj M).moduleObj.toModObj.smul.hom.app U (r, m) =
      M.moduleObj.toModObj.smul.hom.app U (f.hom.app U r, m) := rfl

/-- Converting internal sheaf modules to ordinary sheaves of modules commutes with restriction
of scalars along `f : R ⟶ S`. Both comparison directions act by identity functions on sections. -/
def moduleSheafEquivalence_restrictScalars (f : R ⟶ S) :
    restrictScalarsOfSheafHom J f ⋙ (moduleSheafEquivalence J R).functor ≅
      (moduleSheafEquivalence J S).functor ⋙
        SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map f) :=
  Iso.refl _

/-- Converting ordinary sheaves of modules to internal sheaf modules commutes with
restriction of scalars along `f : R ⟶ S`, by identity functions on sections. -/
def moduleSheafEquivalence_inverse_restrictScalars (f : R ⟶ S) :
    SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map f) ⋙
        (moduleSheafEquivalence J R).inverse ≅
      (moduleSheafEquivalence J S).inverse ⋙ restrictScalarsOfSheafHom J f :=
  Iso.refl _

/-- Restriction of ordinary sheaves of modules along the identity is naturally isomorphic to
the identity functor, with identity section functions in both directions. -/
def sheafRestrictScalarsIdIso (R : Sheaf J CommRingCat.{w}) :
    SheafOfModules.restrictScalars.{w} ((underlyingRingSheafFunctor J).map (𝟙 R)) ≅ 𝟭 _ :=
  Iso.refl _

/-- Restriction of ordinary sheaves of modules along `f ≫ g` is naturally isomorphic to
restriction first along `g` and then along `f`, with identity section functions. -/
def sheafRestrictScalarsCompIso (f : R ⟶ S) (g : S ⟶ T) :
    SheafOfModules.restrictScalars.{w} ((underlyingRingSheafFunctor J).map (f ≫ g)) ≅
      SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map g) ⋙
        SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map f) :=
  Iso.refl _

/-- For the identity map of `R`, restriction of internal sheaf modules is naturally
isomorphic to the identity, via the internal identity-restriction comparison. -/
def restrictScalarsOfSheafHomIdIso (R : Sheaf J CommRingCat.{w}) :
    restrictScalarsOfSheafHom J (𝟙 R) ≅ 𝟭 _ :=
  ModuleObjCat.restrictScalarsIdIso (CommRingObj.sheafCarrier J R)

/-- For `f : R ⟶ S` and `g : S ⟶ T`, restriction of internal sheaf modules along `f ≫ g`
is naturally isomorphic to restriction first along `g` and then along `f`, via the
internal composite-restriction comparison. -/
def restrictScalarsOfSheafHomCompIso (f : R ⟶ S) (g : S ⟶ T) :
    restrictScalarsOfSheafHom J (f ≫ g) ≅
      restrictScalarsOfSheafHom J g ⋙ restrictScalarsOfSheafHom J f :=
  let G := CommRingObj.ringSheafToInternal J
  let f' := G.map f
  let g' := G.map g
  @ModuleObjCat.restrictScalarsCompIso (Sheaf J (Type w)) _ _ _ (G.obj R).X (G.obj S).X
    (G.obj T).X (G.obj R).commRingObj.toRingObj (G.obj S).commRingObj.toRingObj
    (G.obj T).commRingObj.toRingObj f'.hom g'.hom f'.isRingHom g'.isRingHom

/-- On each internal module `M` over the ring of `R`, the restriction square for the identity
followed by the ordinary identity comparison equals evaluation of the internal identity
comparison. -/
theorem moduleSheafEquivalence_restrictScalars_id (R : Sheaf J CommRingCat.{w})
    (M : ModuleObjCat (CommRingObj.sheafCarrier J R)) :
    (moduleSheafEquivalence_restrictScalars J (𝟙 R)).hom.app M ≫
        (sheafRestrictScalarsIdIso J R).hom.app ((moduleSheafEquivalence J R).functor.obj M) =
      (moduleSheafEquivalence J R).functor.map
        ((restrictScalarsOfSheafHomIdIso J R).hom.app M) := by
  apply SheafOfModules.hom_ext
  ext U x
  rfl

/-- On each internal module `M` over the ring of `T`, the restriction square for `f ≫ g`
followed by ordinary composition comparison equals the internal composition comparison
followed by the two successive restriction squares, for `f : R ⟶ S` and `g : S ⟶ T`. -/
theorem moduleSheafEquivalence_restrictScalars_comp (f : R ⟶ S) (g : S ⟶ T)
    (M : ModuleObjCat (CommRingObj.sheafCarrier J T)) :
    (moduleSheafEquivalence_restrictScalars J (f ≫ g)).hom.app M ≫
        (sheafRestrictScalarsCompIso J f g).hom.app ((moduleSheafEquivalence J T).functor.obj M) =
      (moduleSheafEquivalence J R).functor.map
          ((restrictScalarsOfSheafHomCompIso J f g).hom.app M) ≫
        (moduleSheafEquivalence_restrictScalars J f).hom.app
          ((restrictScalarsOfSheafHom J g).obj M) ≫
        (SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map f)).map
          ((moduleSheafEquivalence_restrictScalars J g).hom.app M) := by
  apply SheafOfModules.hom_ext
  ext U x
  rfl

end CategoryTheory.ModuleObj
