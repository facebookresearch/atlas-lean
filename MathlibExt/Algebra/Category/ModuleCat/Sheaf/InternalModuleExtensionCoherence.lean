/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleExtensionComparison

/-!
# Coherence of the extension-of-scalars comparison

On a fixed site, the extension comparison respects identity and composition of
coefficient maps. The ordinary comparisons are the native Mathlib pullback
comparisons, and the internal ones are conjugate to the internal restriction
comparisons for the specified transported adjunctions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe v u w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {R S T : Sheaf J CommRingCat.{w}}

attribute [local instance] CommRingObj.ofSheaf

/-- Under the transported and native adjunctions, the mate of the extension
comparison is the restriction comparison. -/
theorem moduleSheafEquivalence_mate_extendScalars (f : R ⟶ S)
    [(SheafOfModules.pushforward.{w} (F := 𝟭 C) (sameSiteScalarMap J f)).IsRightAdjoint] :
    mateEquiv (internalExtensionRestrictionAdjunction J f)
      (sheafExtensionRestrictionAdjunction J f)
      (moduleSheafEquivalence_extendScalars J f).hom =
        (moduleSheafEquivalence_restrictScalars J f).hom := by
  rw [moduleSheafEquivalence_extendScalars_hom_eq_mate, Equiv.apply_symm_apply]

section Composition

variable (f : R ⟶ S) (g : S ⟶ T)
variable [(SheafOfModules.pushforward.{w} (F := 𝟭 C) (sameSiteScalarMap J f)).IsRightAdjoint]
variable [(SheafOfModules.pushforward.{w} (F := 𝟭 C) (sameSiteScalarMap J g)).IsRightAdjoint]
variable [(SheafOfModules.pushforward.{w} (F := 𝟭 C) (sameSiteScalarMap J (f ≫ g))).IsRightAdjoint]

/-- The ordinary extension comparison for successive coefficient maps is Mathlib's
`pullbackComp`, specialized to identity functors of the site. -/
def sheafExtensionOfScalarsCompIso :
    sheafExtensionOfScalars J f ⋙ sheafExtensionOfScalars J g ≅
      sheafExtensionOfScalars J (f ≫ g) :=
  SheafOfModules.pullbackComp (F := 𝟭 C) (G := 𝟭 C)
    (sameSiteScalarMap J f) (sameSiteScalarMap J g)

/-- The internal extension comparison for successive coefficient maps is conjugate to
internal restriction composition, using the transported extension adjunctions. -/
def internalExtensionOfScalarsCompIso :
    internalExtensionOfScalars J f ⋙ internalExtensionOfScalars J g ≅
      internalExtensionOfScalars J (f ≫ g) :=
  Adjunction.leftAdjointCompIso (internalExtensionRestrictionAdjunction J f)
    (internalExtensionRestrictionAdjunction J g) (internalExtensionRestrictionAdjunction J (f ≫ g))
    (restrictScalarsOfSheafHomCompIso J f g).symm

set_option maxHeartbeats 800000 in
-- The pullback over the composite of two identity site functors uses the same right adjoint.
/-- The mate of ordinary extension composition is the comparison from restriction
along the composite to successive restrictions. -/
theorem sheafExtensionOfScalarsCompIso_mate_hom :
    conjugateEquiv (sheafExtensionRestrictionAdjunction J (f ≫ g))
        ((sheafExtensionRestrictionAdjunction J f).comp
          (sheafExtensionRestrictionAdjunction J g))
        (sheafExtensionOfScalarsCompIso J f g).hom =
      (sheafRestrictScalarsCompIso J f g).hom := by
  unfold sheafExtensionOfScalarsCompIso SheafOfModules.pullbackComp
  rw [Adjunction.leftAdjointCompIso_hom]
  exact (conjugateEquiv _ _).apply_symm_apply _

/-- The mate of the inverse internal extension composition comparison is the inverse
of internal restriction composition. -/
theorem internalExtensionOfScalarsCompIso_mate_inv :
    conjugateEquiv ((internalExtensionRestrictionAdjunction J f).comp
        (internalExtensionRestrictionAdjunction J g))
        (internalExtensionRestrictionAdjunction J (f ≫ g))
        (internalExtensionOfScalarsCompIso J f g).inv =
      (restrictScalarsOfSheafHomCompIso J f g).inv :=
  Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _

/-- The pasting of the extension squares for `f` and `g` equals the square for `f ≫ g`
with the native ordinary and internal extension composition comparisons inserted. -/
theorem moduleSheafEquivalence_extendScalars_comp :
    TwoSquare.vComp (moduleSheafEquivalence_extendScalars J f).hom
        (moduleSheafEquivalence_extendScalars J g).hom =
      TwoSquare.whiskerLeft (TwoSquare.whiskerRight
        (moduleSheafEquivalence_extendScalars J (f ≫ g)).hom
        (sheafExtensionOfScalarsCompIso J f g).hom)
          (internalExtensionOfScalarsCompIso J f g).inv := by
  apply (mateEquiv ((internalExtensionRestrictionAdjunction J f).comp
      (internalExtensionRestrictionAdjunction J g))
      ((sheafExtensionRestrictionAdjunction J f).comp
        (sheafExtensionRestrictionAdjunction J g))).injective
  rw [mateEquiv_hcomp, conjugateEquiv_mateEquiv_vcomp,
    mateEquiv_conjugateEquiv_vcomp, moduleSheafEquivalence_mate_extendScalars,
    moduleSheafEquivalence_mate_extendScalars, moduleSheafEquivalence_mate_extendScalars,
    sheafExtensionOfScalarsCompIso_mate_hom, internalExtensionOfScalarsCompIso_mate_inv]
  ext : 1
  funext N
  apply SheafOfModules.hom_ext
  ext U x
  rfl

end Composition

section Identity

variable (R : Sheaf J CommRingCat.{w})
variable [(SheafOfModules.pushforward.{w} (F := 𝟭 C)
  (sameSiteScalarMap J (𝟙 R))).IsRightAdjoint]

/-- The ordinary identity extension comparison is Mathlib's `pullbackId`. -/
def sheafExtensionOfScalarsIdIso : sheafExtensionOfScalars J (𝟙 R) ≅ 𝟭 _ :=
  SheafOfModules.pullbackId (underlyingRingSheaf J R)

/-- The internal identity extension comparison is conjugate to the identity restriction
comparison for the transported extension adjunction. -/
def internalExtensionOfScalarsIdIso : internalExtensionOfScalars J (𝟙 R) ≅ 𝟭 _ :=
  Adjunction.leftAdjointIdIso (internalExtensionRestrictionAdjunction J (𝟙 R))
    (restrictScalarsOfSheafHomIdIso J R)

/-- After applying the ordinary and internal identity extension comparisons, the extension
square for `𝟙 R` is the identity transformation of the evaluation functor. -/
theorem moduleSheafEquivalence_extendScalars_id :
    TwoSquare.whiskerLeft (TwoSquare.whiskerRight
      (moduleSheafEquivalence_extendScalars J (𝟙 R)).hom
      (sheafExtensionOfScalarsIdIso J R).inv) (internalExtensionOfScalarsIdIso J R).hom =
      𝟙 (moduleSheafEquivalence J R).functor := by
  let ai := internalExtensionRestrictionAdjunction J (𝟙 R)
  let ao := sheafExtensionRestrictionAdjunction J (𝟙 R)
  have ho : conjugateEquiv ao Adjunction.id (sheafExtensionOfScalarsIdIso J R).inv =
      (sheafRestrictScalarsIdIso J R).hom := by
    let e := sheafRestrictScalarsIdIso J R
    change conjugateEquiv ao Adjunction.id ((conjugateIsoEquiv Adjunction.id ao).symm e.symm).inv =
      e.hom
    exact congrArg Iso.inv ((conjugateIsoEquiv Adjunction.id ao).apply_symm_apply e.symm)
  have hi : conjugateEquiv Adjunction.id ai (internalExtensionOfScalarsIdIso J R).hom =
      (restrictScalarsOfSheafHomIdIso J R).inv :=
    Adjunction.conjugateEquiv_leftAdjointIdIso_hom _ _
  apply (mateEquiv Adjunction.id Adjunction.id).injective
  rw [conjugateEquiv_mateEquiv_vcomp, mateEquiv_conjugateEquiv_vcomp,
    moduleSheafEquivalence_mate_extendScalars, ho, hi]
  ext : 1
  funext M
  apply SheafOfModules.hom_ext
  ext U x
  rfl

end Identity

end CategoryTheory.ModuleObj
