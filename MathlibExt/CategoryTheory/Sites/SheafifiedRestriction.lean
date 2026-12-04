/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Sites/CoverLifting.lean` (Mathlib):
Copyright (c) 2021 Andrew Yang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Andrew Yang, Joël Riou
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import MathlibExt.CategoryTheory.Yoneda.UliftRestriction

/-!
# Sheafified restriction along a functor

For an arbitrary `F : C ⥤ D` between sites `(C,J)` and `(D,K)`, sheafified restriction sends
`P : Sheaf K A` to the source sheafification of `F.op ⋙ P.obj`.
It requires only `HasWeakSheafify J A`.
If `F` is cocontinuous for the site topologies and `F.op` has pointwise right Kan extensions
for every source presheaf, this functor is left adjoint to the sheaf-valued right Kan extension.
The conclusion is an ordinary adjunction under weak sheafification.

These are the functor, adjunction and continuous comparison of the TODO named
`sheafPullbackCocontinuous` in Mathlib's `CategoryTheory/Sites/CoverLifting.lean`.

## References

- SGA 4, *Théorie des topos et cohomologie étale des schémas*, Tome 1,
  Exposé III, Proposition 2.3, Lecture Notes in Mathematics 269, Springer, 1972.
-/

@[expose] public section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃ w

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (F : C ⥤ D) (A : Type u₃) [Category.{v₃} A]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- For categories `C`, `D`, `A`, topologies `J` on `C` and `K` on `D`, and
`HasWeakSheafify J A`, the functor `Sheaf K A ⥤ Sheaf J A` sends `P` to
`(presheafToSheaf J A).obj (F.op ⋙ P.obj)` and `η : P ⟶ Q` to
`(presheafToSheaf J A).map (whiskerLeft F.op η.hom)`. It sends identities to identities and
composites to composites. No continuity or cocontinuity of `F` is assumed. -/
noncomputable def sheafifiedRestriction [HasWeakSheafify J A] :
    Sheaf K A ⥤ Sheaf J A :=
  sheafToPresheaf K A ⋙
    (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj F.op ⋙ presheafToSheaf J A

/-- For `HasWeakSheafify J A` and `P : Sheaf K A`, the object of sheafified restriction is
`(presheafToSheaf J A).obj (F.op ⋙ P.obj)`. No continuity or cocontinuity is assumed. -/
@[simp]
lemma sheafifiedRestriction_obj [HasWeakSheafify J A] (P : Sheaf K A) :
    (F.sheafifiedRestriction A J K).obj P =
      (presheafToSheaf J A).obj (F.op ⋙ P.obj) := rfl

/-- For `HasWeakSheafify J A` and a map `η : P ⟶ Q` of `K`-sheaves, sheafified restriction
maps `η` to `(presheafToSheaf J A).map (whiskerLeft F.op η.hom)`.
No continuity or cocontinuity is assumed. -/
@[simp]
lemma sheafifiedRestriction_map [HasWeakSheafify J A] {P Q : Sheaf K A} (η : P ⟶ Q) :
    (F.sheafifiedRestriction A J K).map η =
      (presheafToSheaf J A).map (whiskerLeft F.op η.hom) := rfl

/-- For `HasWeakSheafify J A` and site continuity `F.IsContinuous J K`,
`F.sheafifiedRestriction A J K ≅ F.sheafPushforwardContinuous A J K` is natural in target
sheaves `P`. Its underlying forward component is the sheafification lift of the identity
on `F.op ⋙ P.obj`, and its inverse is `toSheafify J (F.op ⋙ P.obj)`.
Both composites are identities. Cocontinuity is not assumed. -/
noncomputable def sheafifiedRestrictionIsoOfContinuous
    [HasWeakSheafify J A] [F.IsContinuous J K] :
    F.sheafifiedRestriction A J K ≅ F.sheafPushforwardContinuous A J K :=
  isoWhiskerRight
      (F.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
      (presheafToSheaf J A) ≪≫
    isoWhiskerLeft (F.sheafPushforwardContinuous A J K)
      (sheafificationNatIso J A).symm

/-- For `HasWeakSheafify J A`, continuous `F` and `P : Sheaf K A`, the underlying forward
component of `sheafifiedRestrictionIsoOfContinuous` is the source-reflector lift of the
identity of `F.op ⋙ P.obj` into its continuous restriction. -/
@[simp]
lemma sheafifiedRestrictionIsoOfContinuous_hom_app_hom
    [HasWeakSheafify J A] [F.IsContinuous J K] (P : Sheaf K A) :
    ((F.sheafifiedRestrictionIsoOfContinuous A J K).hom.app P).hom =
      sheafifyLift J (𝟙 (F.op ⋙ P.obj))
        ((F.sheafPushforwardContinuous A J K).obj P).property := by
  change ((presheafToSheaf J A).map (𝟙 (F.op ⋙ P.obj))).hom ≫
      (isoSheafify J ((F.sheafPushforwardContinuous A J K).obj P).property).inv = _
  rw [(presheafToSheaf J A).map_id, isoSheafify_inv]
  exact Category.id_comp _

/-- For `HasWeakSheafify J A`, continuous `F` and `P : Sheaf K A`, the underlying inverse
component of `sheafifiedRestrictionIsoOfContinuous` is `toSheafify J (F.op ⋙ P.obj)`. -/
@[simp]
lemma sheafifiedRestrictionIsoOfContinuous_inv_app_hom
    [HasWeakSheafify J A] [F.IsContinuous J K] (P : Sheaf K A) :
    ((F.sheafifiedRestrictionIsoOfContinuous A J K).inv.app P).hom =
      toSheafify J (F.op ⋙ P.obj) := by
  change toSheafify J (F.op ⋙ P.obj) ≫
      ((presheafToSheaf J A).map (𝟙 (F.op ⋙ P.obj))).hom = _
  rw [(presheafToSheaf J A).map_id]
  exact Category.comp_id _

/-- For `HasWeakSheafify J A`, `F.IsCocontinuous J K`, and
`F.op.HasPointwiseRightKanExtension P` for every `P : Cᵒᵖ ⥤ A`, the adjunction is
`F.sheafifiedRestriction A J K ⊣ F.sheafPushforwardCocontinuous A J K`.
Its unit at `P : Sheaf K A` has underlying map
`(F.op.ranAdjunction A).unit.app P.obj ≫ F.op.ran.map (toSheafify J (F.op ⋙ P.obj))`.
Its counit at `Q : Sheaf J A` has underlying map
`sheafifyLift J ((F.op.ranAdjunction A).counit.app Q.obj) Q.property`. The unit and counit satisfy
`L.map (unit.app P) ≫ counit.app (L.obj P) = 𝟙 _` and
`unit.app (R.obj Q) ≫ R.map (counit.app Q) = 𝟙 _`, for the displayed left and right functors
`L` and `R`. No site continuity or finite-limit preservation is assumed. -/
noncomputable def sheafifiedRestrictionAdjunction
    [F.IsCocontinuous J K] [HasWeakSheafify J A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasPointwiseRightKanExtension P] :
    F.sheafifiedRestriction A J K ⊣ F.sheafPushforwardCocontinuous A J K :=
  ((F.op.ranAdjunction A).comp (sheafificationAdjunction J A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf K A) (Functor.FullyFaithful.id _)
    (Iso.refl _)
    (F.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K).symm

section Adjunction

variable [F.IsCocontinuous J K] [HasWeakSheafify J A]
variable [∀ P : Cᵒᵖ ⥤ A, F.op.HasPointwiseRightKanExtension P]

/-- For cocontinuous `F`, `HasWeakSheafify J A` and pointwise right Kan extensions along
`F.op` of every source presheaf, the underlying unit at `P : Sheaf K A` is the right-Kan
unit followed by the right-Kan image of `toSheafify J (F.op ⋙ P.obj)`. -/
@[simp]
lemma sheafifiedRestrictionAdjunction_unit_app_hom (P : Sheaf K A) :
    ((F.sheafifiedRestrictionAdjunction A J K).unit.app P).hom =
      (F.op.ranAdjunction A).unit.app P.obj ≫
        F.op.ran.map (toSheafify J (F.op ⋙ P.obj)) := by
  rw [← ObjectProperty.ι_map _
    (f := (F.sheafifiedRestrictionAdjunction A J K).unit.app P)]
  let adj := (F.op.ranAdjunction A).comp (sheafificationAdjunction J A)
  refine (adj.map_restrictFullyFaithful_unit_app
      (L := F.sheafifiedRestriction A J K)
      (R := F.sheafPushforwardCocontinuous A J K)
      (fullyFaithfulSheafToPresheaf K A) (Functor.FullyFaithful.id _)
      (Iso.refl _)
      (F.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K).symm P).trans ?_
  dsimp only [adj]
  simp only [Functor.id_obj, ObjectProperty.ι_obj, Functor.comp_obj,
    sheafifiedRestriction_obj, whiskeringLeft_obj_obj, Adjunction.comp_unit_app,
    sheafificationAdjunction_unit_app, Iso.refl_hom, NatTrans.id_app, Functor.comp_map,
    ObjectProperty.ι_map, ObjectProperty.FullSubcategory.id_hom, Functor.map_id,
    Iso.symm_hom, sheafPushforwardCocontinuousCompSheafToPresheafIso_inv, Category.assoc]
  change (F.op.ranAdjunction A).unit.app P.obj ≫
      F.op.ran.map (toSheafify J (F.op ⋙ P.obj)) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]

/-- For cocontinuous `F`, `HasWeakSheafify J A` and pointwise right Kan extensions along
`F.op` of every source presheaf, the underlying counit at `Q : Sheaf J A` is
`sheafifyLift J ((F.op.ranAdjunction A).counit.app Q.obj) Q.property`. -/
@[simp]
lemma sheafifiedRestrictionAdjunction_counit_app_hom (Q : Sheaf J A) :
    ((F.sheafifiedRestrictionAdjunction A J K).counit.app Q).hom =
      sheafifyLift J ((F.op.ranAdjunction A).counit.app Q.obj) Q.property := by
  let composed := (F.op.ranAdjunction A).comp (sheafificationAdjunction J A)
  have h := congrArg (fun η ↦ η.hom)
    (composed.map_restrictFullyFaithful_counit_app
      (L := F.sheafifiedRestriction A J K) (R := F.sheafPushforwardCocontinuous A J K)
      (fullyFaithfulSheafToPresheaf K A) (Functor.FullyFaithful.id _) (Iso.refl _)
      (F.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K).symm Q)
  refine h.trans ?_
  rw [Adjunction.comp_counit_app]
  change (𝟙 _ ≫
      (presheafToSheaf J A).map (𝟙 (F.op ⋙ F.op.ran.obj Q.obj)) ≫
      (presheafToSheaf J A).map ((F.op.ranAdjunction A).counit.app Q.obj) ≫
      (sheafificationAdjunction J A).counit.app Q).hom = _
  rw [(presheafToSheaf J A).map_id]
  simp only [Category.id_comp]
  change sheafifyMap J ((F.op.ranAdjunction A).counit.app Q.obj) ≫
      ((sheafificationAdjunction J A).counit.app Q).hom = _
  rw [sheafificationAdjunction_counit_app_val]
  refine (sheafifyMap_sheafifyLift J
    ((F.op.ranAdjunction A).counit.app Q.obj) (𝟙 Q.obj) Q.property).trans ?_
  congr 1
  exact Category.comp_id _

end Adjunction

/-- For `J.Subcanonical`, `K.Subcanonical`, `HasWeakSheafify J (Type (max v₁ v₂ w))` and
`hF : F.FullyFaithful`, restriction followed by source sheafification sends the raised
representable of `F.obj X` to the raised representable of `X`, naturally in `X : C`.
The common value universe is `max v₁ v₂ w`; the source and target hom universes are
independent. At `X`, its underlying forward map is
`sheafifyLift J ((hF.compUliftYonedaRestrictionIso).hom.app X) _`, where the presheaf map sends
`ULift.up g` to `ULift.up (hF.preimage g)`. Its underlying inverse is
`(F.uliftYonedaComparison).app X ≫ toSheafify J _`, where the first map sends `ULift.up f` to
`ULift.up (F.map f)`. Neither continuity nor cocontinuity is assumed. -/
noncomputable def compUliftYonedaSheafifiedRestrictionIso
    [J.Subcanonical] [K.Subcanonical]
    [HasWeakSheafify J (Type max v₁ v₂ w)]
    (hF : F.FullyFaithful) :
    F ⋙ GrothendieckTopology.uliftYoneda.{max v₁ w} K ⋙
        F.sheafifiedRestriction (Type max v₁ v₂ w) J K ≅
      GrothendieckTopology.uliftYoneda.{max v₂ w} J := by
  dsimp only [sheafifiedRestriction]
  exact
    isoWhiskerRight
        (isoWhiskerLeft F
          (GrothendieckTopology.uliftYonedaCompSheafToPresheaf K))
        ((whiskeringLeft Cᵒᵖ Dᵒᵖ (Type max v₁ v₂ w)).obj F.op ⋙
          presheafToSheaf J (Type max v₁ v₂ w)) ≪≫
      isoWhiskerRight hF.compUliftYonedaRestrictionIso
        (presheafToSheaf J (Type max v₁ v₂ w)) ≪≫
      isoWhiskerRight
        (GrothendieckTopology.uliftYonedaCompSheafToPresheaf J).symm
        (presheafToSheaf J (Type max v₁ v₂ w)) ≪≫
      (isoWhiskerLeft
        (GrothendieckTopology.uliftYoneda.{max v₂ w} J)
        (sheafificationNatIso J (Type max v₁ v₂ w))).symm

/-- For subcanonical `J` and `K`, `HasWeakSheafify J (Type (max v₁ v₂ w))` and fully faithful
`F`, the underlying forward component at `X : C` of the sheafified represented-object
comparison is the source-reflector lift of the fully faithful preimage map. -/
@[simp]
lemma compUliftYonedaSheafifiedRestrictionIso_hom_app_hom
    [J.Subcanonical] [K.Subcanonical] [HasWeakSheafify J (Type max v₁ v₂ w)]
    (hF : F.FullyFaithful) (X : C) :
    ((F.compUliftYonedaSheafifiedRestrictionIso J K hF).hom.app X).hom =
      sheafifyLift J ((hF.compUliftYonedaRestrictionIso.{w}).hom.app X)
        ((GrothendieckTopology.uliftYoneda.{max v₂ w} J).obj X).property := by
  let Q := CategoryTheory.uliftYoneda.{max v₂ w}.obj X
  let P := F.op ⋙ CategoryTheory.uliftYoneda.{max v₁ w}.obj (F.obj X)
  let hQ := ((GrothendieckTopology.uliftYoneda.{max v₂ w} J).obj X).property
  change ((presheafToSheaf J _).map (𝟙 P)).hom ≫
      ((presheafToSheaf J _).map ((hF.compUliftYonedaRestrictionIso.{w}).hom.app X)).hom ≫
      ((presheafToSheaf J _).map (𝟙 Q)).hom ≫ (isoSheafify J hQ).inv = _
  simp only [CategoryTheory.Functor.map_id, isoSheafify_inv]
  change sheafifyMap J ((hF.compUliftYonedaRestrictionIso.{w}).hom.app X) ≫
      sheafifyLift J (𝟙 Q) hQ = _
  refine (sheafifyMap_sheafifyLift J
    ((hF.compUliftYonedaRestrictionIso.{w}).hom.app X) (𝟙 Q) hQ).trans ?_
  congr 1

/-- For subcanonical `J` and `K`, `HasWeakSheafify J (Type (max v₁ v₂ w))` and fully faithful
`F`, the underlying inverse component at `X : C` of the sheafified represented-object
comparison is `(F.uliftYonedaComparison).app X ≫ toSheafify J (F.op ⋙ uliftYoneda.obj (F.obj X))`,
where the raised presheaves take values in `Type (max v₁ v₂ w)`. -/
@[simp]
lemma compUliftYonedaSheafifiedRestrictionIso_inv_app_hom
    [J.Subcanonical] [K.Subcanonical] [HasWeakSheafify J (Type max v₁ v₂ w)]
    (hF : F.FullyFaithful) (X : C) :
    ((F.compUliftYonedaSheafifiedRestrictionIso J K hF).inv.app X).hom =
      (F.uliftYonedaComparison.{w}).app X ≫
        toSheafify J (F.op ⋙ CategoryTheory.uliftYoneda.{max v₁ w}.obj (F.obj X)) := by
  let Q := CategoryTheory.uliftYoneda.{max v₂ w}.obj X
  let P := F.op ⋙ CategoryTheory.uliftYoneda.{max v₁ w}.obj (F.obj X)
  change toSheafify J Q ≫ ((presheafToSheaf J _).map (𝟙 Q)).hom ≫
      ((presheafToSheaf J _).map ((hF.compUliftYonedaRestrictionIso.{w}).inv.app X)).hom ≫
      ((presheafToSheaf J _).map (𝟙 P)).hom = _
  simp only [CategoryTheory.Functor.map_id]
  change toSheafify J Q ≫ sheafifyMap J ((F.uliftYonedaComparison.{w}).app X) = _
  exact (toSheafify_naturality J ((F.uliftYonedaComparison.{w}).app X)).symm

end CategoryTheory.Functor
