/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Adjunction.Mates
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleRestriction

/-!
# Extension of scalars for internal sheaf modules

For a map of commutative-ring-valued sheaves on a fixed site, use Mathlib's
module pullback along the identity functor of the site. When that pullback
exists, transporting it through the fixed-ring equivalences makes it left
adjoint to internal restriction. The extension comparison is the mate of the
restriction comparison for these specified adjunctions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor Category
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe v u w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {R S : Sheaf J CommRingCat.{w}} (f : R ⟶ S)

attribute [local instance] CommRingObj.ofSheaf

/-- The map of ring-valued sheaves induced by `f`, regarded as a map to the pushforward
along the identity functor of the site. Its components are the original ring maps. -/
abbrev sameSiteScalarMap : underlyingRingSheaf J R ⟶
    ((𝟭 C).sheafPushforwardContinuous RingCat J J).obj (underlyingRingSheaf J S) :=
  (underlyingRingSheafFunctor J).map f

variable [(SheafOfModules.pushforward.{w} (F := 𝟭 C) (sameSiteScalarMap J f)).IsRightAdjoint]

/-- The ordinary extension along `f` is Mathlib's pullback of sheaves of modules along the
identity of the site and the underlying map of ring sheaves. -/
abbrev sheafExtensionOfScalars : SheafOfModules.{w} (underlyingRingSheaf J R) ⥤
    SheafOfModules.{w} (underlyingRingSheaf J S) :=
  SheafOfModules.pullback (F := 𝟭 C) (sameSiteScalarMap J f)

/-- Mathlib's pullback–pushforward adjunction at the identity of the site, whose right
adjoint is the ordinary restriction of scalars. -/
abbrev sheafExtensionRestrictionAdjunction : sheafExtensionOfScalars J f ⊣
    SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map f) :=
  SheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) (sameSiteScalarMap J f)

/-- Transport ordinary extension of scalars through the two fixed-ring module equivalences. -/
def internalExtensionOfScalars : ModuleObjCat (CommRingObj.sheafCarrier J R) ⥤
    ModuleObjCat (CommRingObj.sheafCarrier J S) :=
  (moduleSheafEquivalence J R).functor ⋙ sheafExtensionOfScalars J f ⋙
    (moduleSheafEquivalence J S).inverse

/-- The ordinary restriction functor conjugated by the fixed-ring equivalences is
isomorphic to internal restriction via the restriction square and the source equivalence unit. -/
def transportedRestrictionIso :
    ((moduleSheafEquivalence J S).functor ⋙
      SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map f)) ⋙
      (moduleSheafEquivalence J R).inverse ≅ restrictScalarsOfSheafHom J f :=
  isoWhiskerRight (moduleSheafEquivalence_restrictScalars J f).symm
      (moduleSheafEquivalence J R).inverse ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (restrictScalarsOfSheafHom J f) (moduleSheafEquivalence J R).unitIso.symm ≪≫
    Functor.rightUnitor _

/-- The transported extension is left adjoint to the actual internal restriction functor. -/
def internalExtensionRestrictionAdjunction :
    internalExtensionOfScalars J f ⊣ restrictScalarsOfSheafHom J f :=
  ((moduleSheafEquivalence J R).toAdjunction.comp
    ((sheafExtensionRestrictionAdjunction J f).comp
      (moduleSheafEquivalence J S).symm.toAdjunction)).ofNatIsoRight
    (transportedRestrictionIso J f)

/-- Ordinary extension after evaluation agrees with evaluation after internal extension.
The forward comparison is the inverse counit of the target fixed-ring equivalence,
whiskered by evaluation followed by ordinary extension. -/
def moduleSheafEquivalence_extendScalars :
    (moduleSheafEquivalence J R).functor ⋙ sheafExtensionOfScalars J f ≅
      internalExtensionOfScalars J f ⋙ (moduleSheafEquivalence J S).functor :=
  isoWhiskerLeft ((moduleSheafEquivalence J R).functor ⋙ sheafExtensionOfScalars J f)
    (moduleSheafEquivalence J S).counitIso.symm

/-- The extension and restriction squares intertwine the units of the internal and ordinary
extension–restriction adjunctions at each internal module `M`. -/
theorem moduleSheafEquivalence_extendScalars_unit
    (M : ModuleObjCat (CommRingObj.sheafCarrier J R)) :
    (moduleSheafEquivalence J R).functor.map
        ((internalExtensionRestrictionAdjunction J f).unit.app M) ≫
      (moduleSheafEquivalence_restrictScalars J f).hom.app
        ((internalExtensionOfScalars J f).obj M) =
    (sheafExtensionRestrictionAdjunction J f).unit.app
        ((moduleSheafEquivalence J R).functor.obj M) ≫
      (SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map f)).map
        ((moduleSheafEquivalence_extendScalars J f).hom.app M) := by
  let e := moduleSheafEquivalence J R
  let e' := moduleSheafEquivalence J S
  let adj := sheafExtensionRestrictionAdjunction J f
  let L := sheafExtensionOfScalars J f
  let B := SheafOfModules.restrictScalars ((underlyingRingSheafFunctor J).map f)
  let X := (restrictScalarsOfSheafHom J f).obj ((internalExtensionOfScalars J f).obj M)
  let q : e.functor.obj M ⟶ e.functor.obj X :=
    adj.unit.app (e.functor.obj M) ≫ B.map (e'.counitInv.app (L.obj (e.functor.obj M)))
  have h : (internalExtensionRestrictionAdjunction J f).unit.app M =
      e.unit.app M ≫ e.inverse.map q ≫ e.unitInv.app X := by
    unfold internalExtensionRestrictionAdjunction
    rfl
  have hβ : (moduleSheafEquivalence_restrictScalars J f).hom.app
      ((internalExtensionOfScalars J f).obj M) = 𝟙 (e.functor.obj X) := rfl
  change e.functor.map ((internalExtensionRestrictionAdjunction J f).unit.app M) ≫ _ = q
  rw [h, hβ]
  calc
    _ = e.functor.map (e.unit.app M ≫ e.inverse.map q ≫ e.unitInv.app X) := Category.comp_id _
    _ = q := by
      simp only [Functor.map_comp, Equivalence.fun_inv_map, ← Equivalence.counit_app_functor,
        Category.assoc, Equivalence.counitIso_inv_hom_id_app, Category.comp_id]
      exact (e.functor_unit_comp_assoc M q).trans (Category.id_comp q)

/-- The forward map of the extension comparison is the left mate of the forward map of the
restriction comparison, for the specified internal and ordinary adjunctions. -/
theorem moduleSheafEquivalence_extendScalars_hom_eq_mate :
    (moduleSheafEquivalence_extendScalars J f).hom =
      (mateEquiv (internalExtensionRestrictionAdjunction J f)
        (sheafExtensionRestrictionAdjunction J f)).symm
        (moduleSheafEquivalence_restrictScalars J f).hom := by
  ext : 1
  funext M
  apply ((sheafExtensionRestrictionAdjunction J f).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  exact (moduleSheafEquivalence_extendScalars_unit J f M).symm.trans
    (unit_mateEquiv_symm _ _ (moduleSheafEquivalence_restrictScalars J f).hom M)

/-- The extension and restriction squares intertwine the counits of the internal and ordinary
extension–restriction adjunctions at each internal target module `N`. -/
theorem moduleSheafEquivalence_extendScalars_counit
    (N : ModuleObjCat (CommRingObj.sheafCarrier J S)) :
    (sheafExtensionOfScalars J f).map ((moduleSheafEquivalence_restrictScalars J f).hom.app N) ≫
        (sheafExtensionRestrictionAdjunction J f).counit.app
          ((moduleSheafEquivalence J S).functor.obj N) =
      (moduleSheafEquivalence_extendScalars J f).hom.app
          ((restrictScalarsOfSheafHom J f).obj N) ≫
        (moduleSheafEquivalence J S).functor.map
          ((internalExtensionRestrictionAdjunction J f).counit.app N) := by
  rw [moduleSheafEquivalence_extendScalars_hom_eq_mate]
  exact mateEquiv_counit_symm _ _ (moduleSheafEquivalence_restrictScalars J f).hom N

end CategoryTheory.ModuleObj
