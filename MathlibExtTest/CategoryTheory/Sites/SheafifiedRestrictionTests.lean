/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Sites.SheafifiedRestriction

/-!
The arbitrary-functor and weak-sheafification checks prevent extra hypotheses. The consumers
compute both components of each comparison and the adjunction unit and counit, and retain
independent parameter and hom universes. A two-object discrete site verifies that source
reflection collapses one object's sections while retaining the other object's values, and
computes a reflected nonidentity map and an adjunction transpose on those values. The
identity restriction there is cocontinuous but not continuous.
-/

open CategoryTheory

universe w t v₁ v₂ v₃ u₁ u₂ u₃

namespace SheafifiedRestrictionTests

noncomputable section

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (F : C ⥤ D) (A : Type u₃) [Category.{v₃} A]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

-- No continuity, cocontinuity, or preservation of finite limits is assumed.
example [HasWeakSheafify J A] (P : Sheaf K A) :
    (F.sheafifiedRestriction A J K).obj P =
      (presheafToSheaf J A).obj (F.op ⋙ P.obj) := by simp

example [HasWeakSheafify J A] {P Q : Sheaf K A} (η : P ⟶ Q) :
    (F.sheafifiedRestriction A J K).map η =
      (presheafToSheaf J A).map (Functor.whiskerLeft F.op η.hom) := by simp

-- Identity restriction is exactly Mathlib's native symmetric sheafification isomorphism.
example [HasWeakSheafify J A] :
    (𝟭 C).sheafifiedRestriction A J J ≅ 𝟭 (Sheaf J A) :=
  (sheafificationNatIso J A).symm

example [HasWeakSheafify J A] (P : Sheaf J A) :
    ((sheafificationNatIso J A).symm.hom.app P).hom =
      sheafifyLift J (𝟙 P.obj) P.property := by
  simp only [sheafificationNatIso, sheafificationIso, isoSheafify_inv]
  rfl

example [HasWeakSheafify J A] (P : Sheaf J A) :
    ((sheafificationNatIso J A).symm.inv.app P).hom = toSheafify J P.obj := rfl

example [HasWeakSheafify J A] (P : Sheaf J A) :
    (sheafificationNatIso J A).symm.inv.app P ≫
        (sheafificationNatIso J A).symm.hom.app P = 𝟙 P :=
  (sheafificationNatIso J A).symm.inv_hom_id_app P

example [HasWeakSheafify J A] (P : Sheaf J A) :
    (sheafificationNatIso J A).symm.hom.app P ≫
        (sheafificationNatIso J A).symm.inv.app P = 𝟙 _ :=
  (sheafificationNatIso J A).symm.hom_inv_id_app P

-- Raw continuous restriction agrees with source reflection in both directions.
example [HasWeakSheafify J A] [F.IsContinuous J K] (P : Sheaf K A) :
    ((F.sheafifiedRestrictionIsoOfContinuous A J K).inv.app P).hom =
      toSheafify J (F.op ⋙ P.obj) := by
  rw [F.sheafifiedRestrictionIsoOfContinuous_inv_app_hom A J K P]

example [HasWeakSheafify J A] [F.IsContinuous J K] (P : Sheaf K A) :
    ((F.sheafifiedRestrictionIsoOfContinuous A J K).hom.app P).hom =
      sheafifyLift J (𝟙 (F.op ⋙ P.obj))
        ((F.sheafPushforwardContinuous A J K).obj P).property := by
  rw [F.sheafifiedRestrictionIsoOfContinuous_hom_app_hom A J K P]

example [HasWeakSheafify J A] [F.IsContinuous J K] {P Q : Sheaf K A} (η : P ⟶ Q) :
    (F.sheafPushforwardContinuous A J K).map η ≫
        (F.sheafifiedRestrictionIsoOfContinuous A J K).inv.app Q =
      (F.sheafifiedRestrictionIsoOfContinuous A J K).inv.app P ≫
        (F.sheafifiedRestriction A J K).map η :=
  (F.sheafifiedRestrictionIsoOfContinuous A J K).inv.naturality η

section Adjunction

variable [F.IsCocontinuous J K] [HasWeakSheafify J A]
variable [∀ P : Cᵒᵖ ⥤ A, F.op.HasPointwiseRightKanExtension P]

-- Both directions of the hom-set bijection are exercised on actual sheaf morphisms.
example {P : Sheaf K A} {Q : Sheaf J A}
    (f : (F.sheafifiedRestriction A J K).obj P ⟶ Q) :
    ((F.sheafifiedRestrictionAdjunction A J K).homEquiv P Q).symm
        ((F.sheafifiedRestrictionAdjunction A J K).homEquiv P Q f) = f :=
  ((F.sheafifiedRestrictionAdjunction A J K).homEquiv P Q).symm_apply_apply f

example {P : Sheaf K A} {Q : Sheaf J A}
    (g : P ⟶ (F.sheafPushforwardCocontinuous A J K).obj Q) :
    (F.sheafifiedRestrictionAdjunction A J K).homEquiv P Q
        (((F.sheafifiedRestrictionAdjunction A J K).homEquiv P Q).symm g) = g :=
  ((F.sheafifiedRestrictionAdjunction A J K).homEquiv P Q).apply_symm_apply g

example (P : Sheaf K A) :
    (F.sheafifiedRestriction A J K).map
        ((F.sheafifiedRestrictionAdjunction A J K).unit.app P) ≫
      (F.sheafifiedRestrictionAdjunction A J K).counit.app
        ((F.sheafifiedRestriction A J K).obj P) = 𝟙 _ :=
  (F.sheafifiedRestrictionAdjunction A J K).left_triangle_components P

example (Q : Sheaf J A) :
    (F.sheafifiedRestrictionAdjunction A J K).unit.app
        ((F.sheafPushforwardCocontinuous A J K).obj Q) ≫
      (F.sheafPushforwardCocontinuous A J K).map
        ((F.sheafifiedRestrictionAdjunction A J K).counit.app Q) = 𝟙 _ :=
  (F.sheafifiedRestrictionAdjunction A J K).right_triangle_components Q

-- The public unit formula computes the right-Kan unit followed by source reflection.
example (P : Sheaf K A) :
    ((F.sheafifiedRestrictionAdjunction A J K).unit.app P).hom =
      (F.op.ranAdjunction A).unit.app P.obj ≫
        F.op.ran.map (toSheafify J (F.op ⋙ P.obj)) := by
  rw [F.sheafifiedRestrictionAdjunction_unit_app_hom A J K P]

-- The counit is the source-reflector lift of the right-Kan counit.
example (Q : Sheaf J A) :
    ((F.sheafifiedRestrictionAdjunction A J K).counit.app Q).hom =
      sheafifyLift J ((F.op.ranAdjunction A).counit.app Q.obj) Q.property := by
  rw [F.sheafifiedRestrictionAdjunction_counit_app_hom A J K Q]

end Adjunction

-- Represented-object comparisons do not require site continuity or cocontinuity.
example [J.Subcanonical] [K.Subcanonical]
    [HasWeakSheafify J (Type max v₁ v₂ w)] (hF : F.FullyFaithful)
    {I : Type t} (X : I → C) (i : I) :
    (F.sheafifiedRestriction (Type max v₁ v₂ w) J K).obj
        ((GrothendieckTopology.uliftYoneda.{max v₁ w} K).obj (F.obj (X i))) ≅
      (GrothendieckTopology.uliftYoneda.{max v₂ w} J).obj (X i) :=
  (F.compUliftYonedaSheafifiedRestrictionIso J K hF).app (X i)

example [J.Subcanonical] [K.Subcanonical]
    [HasWeakSheafify J (Type max v₁ v₂ w)] (hF : F.FullyFaithful)
    {X Y : C} (f : X ⟶ Y) :
    (F ⋙ GrothendieckTopology.uliftYoneda.{max v₁ w} K ⋙
        F.sheafifiedRestriction (Type max v₁ v₂ w) J K).map f ≫
        (F.compUliftYonedaSheafifiedRestrictionIso J K hF).hom.app Y =
      (F.compUliftYonedaSheafifiedRestrictionIso J K hF).hom.app X ≫
        (GrothendieckTopology.uliftYoneda.{max v₂ w} J).map f :=
  (F.compUliftYonedaSheafifiedRestrictionIso J K hF).hom.naturality f

-- The inverse is the canonical arrow map followed by source reflection.
example [J.Subcanonical] [K.Subcanonical]
    [HasWeakSheafify J (Type max v₁ v₂ w)] (hF : F.FullyFaithful) (X : C) :
    ((F.compUliftYonedaSheafifiedRestrictionIso J K hF).inv.app X).hom =
      (F.uliftYonedaComparison.{w}).app X ≫
        toSheafify J (F.op ⋙ CategoryTheory.uliftYoneda.{max v₁ w}.obj (F.obj X)) := by
  exact F.compUliftYonedaSheafifiedRestrictionIso_inv_app_hom J K hF X

-- The forward map is the source-reflector lift of the fully faithful preimage map.
example [J.Subcanonical] [K.Subcanonical]
    [HasWeakSheafify J (Type max v₁ v₂ w)] (hF : F.FullyFaithful) (X : C) :
    ((F.compUliftYonedaSheafifiedRestrictionIso J K hF).hom.app X).hom =
      sheafifyLift J ((hF.compUliftYonedaRestrictionIso.{w}).hom.app X)
        ((GrothendieckTopology.uliftYoneda.{max v₂ w} J).obj X).property := by
  exact F.compUliftYonedaSheafifiedRestrictionIso_hom_app_hom J K hF X

example [J.Subcanonical] [K.Subcanonical]
    [HasWeakSheafify J (Type max v₁ v₂ w)] (hF : F.FullyFaithful) (X : C) :
    (F.compUliftYonedaSheafifiedRestrictionIso J K hF).inv.app X ≫
        (F.compUliftYonedaSheafifiedRestrictionIso J K hF).hom.app X = 𝟙 _ :=
  (F.compUliftYonedaSheafifiedRestrictionIso J K hF).inv_hom_id_app X

namespace Concrete

open Opposite

private abbrev Site := Discrete Bool
private abbrev collapsedPoint : Site := Discrete.mk false
private abbrev retainedPoint : Site := Discrete.mk true

-- The only added generator is the empty family at `false`; `true` retains its values.
private def emptyAtFalse : Coverage Site where
  coverings X := {R | X = collapsedPoint ∧ R = ⊥}
  pullback := by
    intro X Y f R hR
    obtain ⟨rfl, rfl⟩ := hR
    have hY : Y = collapsedPoint := Discrete.ext (Discrete.eq_of_hom f)
    subst Y
    refine ⟨⊥, ⟨rfl, rfl⟩, ?_⟩
    intro Z g hg
    exact hg.elim

private abbrev sourceTopology := emptyAtFalse.toGrothendieck
private abbrev targetTopology : GrothendieckTopology Site := ⊥
private abbrev restriction : Site ⥤ Site := 𝟭 Site

private def input : Sheaf targetTopology (Type 0) :=
  ⟨(Discrete.opposite Bool).functor ⋙ Discrete.functor (fun _ : Bool ↦ Bool),
    Presheaf.isSheaf_bot _⟩

private def outputType : Bool → Type
  | false => PUnit
  | true => Bool

private def outputPresheaf : Siteᵒᵖ ⥤ Type :=
  (Discrete.opposite Bool).functor ⋙ Discrete.functor outputType

private def output : Sheaf sourceTopology (Type 0) := ⟨outputPresheaf, by
  rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_coverage]
  intro X R hR
  obtain ⟨rfl, rfl⟩ := hR
  intro family _
  refine ⟨PUnit.unit, ?_, fun candidate _ ↦ ?_⟩
  · intro Y f hf
    exact hf.elim
  · change PUnit at candidate
    exact Subsingleton.elim candidate PUnit.unit⟩

private def collapse : input.obj ⟶ output.obj :=
  Functor.whiskerLeft (Discrete.opposite Bool).functor
    (Discrete.natTrans (fun X ↦ by
      rcases X with ⟨value⟩
      cases value
      · exact TypeCat.ofHom (fun _ ↦ PUnit.unit)
      · exact 𝟙 Bool))

private def negation : input ⟶ input :=
  ⟨Functor.whiskerLeft (Discrete.opposite Bool).functor
    (Discrete.natTrans (fun _ ↦ TypeCat.ofHom Bool.not))⟩

private abbrev left := restriction.sheafifiedRestriction (Type 0) sourceTopology targetTopology
private abbrev reflected := left.obj input
private abbrev image (point : Site) (value : Bool) :=
  (toSheafify sourceTopology input.obj).app (op point) value

private def coordinate : reflected ⟶ output :=
  ⟨sheafifyLift sourceTopology collapse output.property⟩

private theorem coordinate_image (value : Bool) :
    coordinate.hom.app (op retainedPoint) (image retainedPoint value) = value :=
  congrArg (fun η ↦ η.app (op retainedPoint) value)
    (toSheafify_sheafifyLift sourceTopology collapse output.property)

private theorem empty_covers_collapsedPoint :
    (⊥ : Sieve collapsedPoint) ∈ sourceTopology collapsedPoint := by
  have hgen := Coverage.Saturate.of collapsedPoint (⊥ : Presieve collapsedPoint)
    (show (⊥ : Presieve collapsedPoint) ∈ emptyAtFalse collapsedPoint from ⟨rfl, rfl⟩)
  simpa using Coverage.mem_toGrothendieck.mpr hgen

-- Source sheafification genuinely collapses distinct sections at the empty covering family.
example : image collapsedPoint false = image collapsedPoint true := by
  apply (reflected.property.isSheafFor (⊥ : Sieve collapsedPoint)
    empty_covers_collapsedPoint).isSeparatedFor.ext
  intro Y f hf
  exact hf.elim

-- The other object's values are not collapsed: the coordinate reads the original Boolean.
example : image retainedPoint false ≠ image retainedPoint true := by
  intro equality
  have h := congrArg (coordinate.hom.app (op retainedPoint)) equality
  rw [coordinate_image, coordinate_image] at h
  cases h

-- The reflected nonidentity map negates the actual retained section.
example (value : Bool) :
    coordinate.hom.app (op retainedPoint)
        ((left.map negation).hom.app (op retainedPoint) (image retainedPoint value)) = !value := by
  have h := congrArg (fun η ↦ η.app (op retainedPoint) value)
    (toSheafify_naturality sourceTopology negation.hom)
  change image retainedPoint (!value) =
    (left.map negation).hom.app (op retainedPoint) (image retainedPoint value) at h
  rw [← h]
  exact coordinate_image (!value)

private instance : restriction.IsCocontinuous sourceTopology targetTopology where
  cover_lift {U} {S} hS := by
    simpa using (bot_le : targetTopology ≤ sourceTopology) U hS

-- The restriction is cocontinuous but not continuous: restricting `input` leaves two
-- amalgamations of the empty family at `false`, so `Functor.sheafAdjunctionCocontinuous`,
-- which also needs continuity, does not apply on this site.
example : ¬ restriction.IsContinuous sourceTopology targetTopology := by
  intro hcontinuous
  have hsheaf := restriction.op_comp_isSheaf_of_types sourceTopology targetTopology input
  have h := (hsheaf (⊥ : Sieve collapsedPoint) empty_covers_collapsedPoint).isSeparatedFor.ext
    (t₁ := (false : Bool)) (t₂ := true) (fun _ _ hf ↦ hf.elim)
  exact Bool.false_ne_true h

private instance (P : Siteᵒᵖ ⥤ Type 0) : restriction.op.HasPointwiseRightKanExtension P :=
  fun _ ↦ inferInstance

private abbrev adj :=
  restriction.sheafifiedRestrictionAdjunction (Type 0) sourceTopology targetTopology

private abbrev transpose : input ⟶
    (restriction.sheafPushforwardCocontinuous (Type 0) sourceTopology targetTopology).obj output :=
  adj.homEquiv input output coordinate

private theorem transpose_hom :
    transpose.hom =
      (restriction.op.ranAdjunction (Type 0)).homEquiv input.obj output.obj collapse := by
  rw [Adjunction.homEquiv_unit]
  change (adj.unit.app input).hom ≫ restriction.op.ran.map coordinate.hom = _
  rw [restriction.sheafifiedRestrictionAdjunction_unit_app_hom
    (Type 0) sourceTopology targetTopology input]
  change ((restriction.op.ranAdjunction (Type 0)).unit.app input.obj ≫
      restriction.op.ran.map (toSheafify sourceTopology input.obj)) ≫
      restriction.op.ran.map (sheafifyLift sourceTopology collapse output.property) =
    (restriction.op.ranAdjunction (Type 0)).unit.app input.obj ≫ restriction.op.ran.map collapse
  rw [Category.assoc, ← restriction.op.ran.map_comp, toSheafify_sheafifyLift]

-- The sheaf adjunction's transpose, read through its Kan counit, returns the retained section.
example (value : Bool) :
    ((restriction.op.ranAdjunction (Type 0)).counit.app output.obj).app (op retainedPoint)
        (transpose.hom.app (op retainedPoint) value) = value := by
  have h := Equiv.symm_apply_apply
    ((restriction.op.ranAdjunction (Type 0)).homEquiv input.obj output.obj) collapse
  rw [Adjunction.homEquiv_counit] at h
  have reading := congrArg (fun η ↦ η.app (op retainedPoint) value) h
  refine Eq.trans ?_ reading
  exact congrArg
    (((restriction.op.ranAdjunction (Type 0)).counit.app output.obj).app (op retainedPoint))
    (congrArg (fun η ↦ η.app (op retainedPoint) value) transpose_hom)

end Concrete

end

end SheafifiedRestrictionTests
