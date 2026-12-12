/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Monoidal.Closed.CoefficientShuffleNaturality
import MathlibExt.CategoryTheory.Monoidal.Closed.ComparisonCompositionIsos
import MathlibExt.CategoryTheory.Monoidal.Closed.ComparisonEvaluationIsos
import MathlibExt.CategoryTheory.Monoidal.Closed.CompositionParameterIsos
import MathlibExt.CategoryTheory.Monoidal.Closed.EquivalenceBifunctorComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.HomObjectRelabelling
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentClosedEquivalence
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentComparisonCoherence
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentEnrichedCompositionComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentEnrichedIdentityComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentInternalCurrying
import MathlibExt.CategoryTheory.Monoidal.Closed.IndependentProductComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingEvaluation
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingMapNaturality
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingParameterIsomorphisms
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurryingSourceNaturality
import MathlibExt.CategoryTheory.Monoidal.Closed.IsoHomCurrying
import MathlibExt.CategoryTheory.Monoidal.Closed.IsoHomOperations
import MathlibExt.CategoryTheory.Monoidal.Closed.MixedBifunctorParameters
import MathlibExt.CategoryTheory.Monoidal.Closed.NamedMorphismComparison
import MathlibExt.CategoryTheory.Monoidal.Closed.NaturalBifunctorParameters
import MathlibExt.CategoryTheory.Monoidal.Closed.Opposite
import MathlibExt.CategoryTheory.Monoidal.Closed.OriginalLoopInterchangeGeometry
import MathlibExt.CategoryTheory.Monoidal.Closed.ReplacementEnrichedOperations
import MathlibExt.CategoryTheory.Monoidal.Closed.ReplacementInternalCurrying
import MathlibExt.CategoryTheory.Monoidal.Closed.RepresentedEvaluationNaturality
import MathlibExt.CategoryTheory.Monoidal.Closed.UncurryComposition
import MathlibExt.CategoryTheory.Monoidal.Closed.UnitCotensorAction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.InternalHomInterchangeClients
import MathlibExtTest.CategoryTheory.Monoidal.Closed.IsoHomIndependentUniverses
import MathlibExtTest.CategoryTheory.Monoidal.Closed.UncurryComposition
import MathlibExt.CategoryTheory.Monoidal.Closed.CoefficientShuffle
import MathlibExt.CategoryTheory.Monoidal.Closed.InternalHomInterchange
import MathlibExt.CategoryTheory.Monoidal.Closed.UnitEvaluation

/-!
# Closed imports on changed objects and independent universes

The complete producer set and all three original test modules are imported together.
The clients use independent category, Hom, and index universes, unit tensors as changed
represented objects, arbitrary source and target maps, and the canonical product comparison.
The final probes use only individually closed objects and exclude a global closedness assumption.
-/

set_option autoImplicit false
noncomputable section

universe u v w uC vC uD vD uE vE

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open scoped MonoidalCategory MonoidalClosed

namespace MathlibExtTest.ClosedImportIntegrity

section FunctorComparison

open CategoryTheory.MonoidalClosedComparison

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  (F : C ⥤ D) [PreservesFiniteProducts F]

example {A A' B B' : C} (a : A' ⟶ A) (b : B ⟶ B') :
    F.map ((pre a).app B ≫ (ihom A').map b) ≫ (comparison F A').app B' =
      (comparison F A).app B ≫ (pre (F.map a)).app (F.obj B) ≫
        (ihom (F.obj A')).map (F.map b) :=
  comparison_map F a b

-- All three object changes below are actual unitors, rather than reflexive comparisons.
example (A B H : C) (j : H ⟶ (ihom A).obj B) :
    (𝟙_ D ⊗ F.obj A) ◁ comparisonAfterIsos F A B H
        (𝟙_ D ⊗ F.obj A) (F.obj B ⊗ 𝟙_ D) (𝟙_ D ⊗ F.obj H)
        (λ_ (F.obj A)).symm (ρ_ (F.obj B)).symm (λ_ (F.obj H)).symm j ≫
      (ihom.ev (𝟙_ D ⊗ F.obj A)).app (F.obj B ⊗ 𝟙_ D) =
      ((λ_ (F.obj A)).hom ⊗ₘ (λ_ (F.obj H)).hom) ≫ inv (prodComparison F A H) ≫
        F.map (uncurry j) ≫ (ρ_ (F.obj B)).inv :=
  comparisonAfterIsos_evaluation F A B H _ _ _ _ _ _ j

example (A B : C) (f : A ⟶ B) :
    inv (terminalComparison F) ≫ F.map (curry' f) ≫
        (λ_ (F.obj ((ihom A).obj B))).inv ≫
        comparisonAfterIsos F A B ((ihom A).obj B)
          (𝟙_ D ⊗ F.obj A) (F.obj B ⊗ 𝟙_ D) (𝟙_ D ⊗ F.obj ((ihom A).obj B))
          (λ_ (F.obj A)).symm (ρ_ (F.obj B)).symm
          (λ_ (F.obj ((ihom A).obj B))).symm (𝟙 _) =
      curry' ((λ_ (F.obj A)).hom ≫ F.map f ≫ (ρ_ (F.obj B)).inv) :=
  comparisonAfterIsos_namedMorphism F A B _ _ _ _ _ _ _ (𝟙 _) f (curry' f)
    (Category.comp_id _)

-- The middle arrow is arbitrary; its source and target need not be the same object.
example (A B P X : C) (m : B ⟶ P) :
    inv (prodComparison F ((ihom A).obj B) ((ihom P).obj X)) ≫
        F.map ((ihom A).obj B ◁ (pre m).app X ≫ MonoidalClosed.comp A B X) ≫
        (comparison F A).app X =
      ((comparison F A).app B ⊗ₘ
        ((comparison F P).app X ≫ (pre (F.map m)).app (F.obj X))) ≫
          MonoidalClosed.comp (F.obj A) (F.obj B) (F.obj X) := by
  have hc :
      ((ihom A).obj B ◁ (pre m).app X ≫ MonoidalClosed.comp A B X) ≫ 𝟙 _ =
        ((𝟙 ((ihom A).obj B)) ⊗ₘ (𝟙 ((ihom P).obj X) ≫ (pre m).app X)) ≫
          MonoidalClosed.comp A B X := by
    simp only [Category.comp_id, Category.id_comp, tensorHom_def, id_whiskerRight]
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using
    comparison_compositionWithMiddle F A B P X _ _ _ (𝟙 _) (𝟙 _) (𝟙 _) m
      ((ihom A).obj B ◁ (pre m).app X ≫ MonoidalClosed.comp A B X) hc

example (A : C) :
    replacementIdentity F A (λ_ (F.obj ((ihom A).obj A))).symm ≫
        replacementHomComparison F A A (λ_ (F.obj A)).symm (λ_ (F.obj A)).symm
          (λ_ (F.obj ((ihom A).obj A))).symm =
      MonoidalClosed.id (𝟙_ D ⊗ F.obj A) :=
  replacementIdentity_comparison F A _ _

example (A B X : C) :
    (comparison F (A ⊗ B)).app X ≫ (pre (inv (prodComparison F A B))).app (F.obj X) ≫
        (ihomCurryIso (F.obj A) (F.obj B) (F.obj X)).hom =
      F.map ((ihomCurryIso A B X).hom) ≫ (comparison F B).app ((ihom A).obj X) ≫
        (ihom (F.obj B)).map ((comparison F A).app X) :=
  comparison_currying F A B X

-- The product and inner triangles are proved from the canonical product map and unitors.
example (A B X : C) :
    let HAX := 𝟙_ D ⊗ F.obj ((ihom A).obj X)
    let HPX := 𝟙_ D ⊗ F.obj ((ihom (A ⊗ B)).obj X)
    let HBM := 𝟙_ D ⊗ F.obj ((ihom B).obj ((ihom A).obj X))
    let rAX : F.obj ((ihom A).obj X) ≅ HAX := (λ_ _).symm
    let rPX : F.obj ((ihom (A ⊗ B)).obj X) ≅ HPX := (λ_ _).symm
    let rBM : F.obj ((ihom B).obj ((ihom A).obj X)) ≅ HBM := (λ_ _).symm
    replacementCurrying F A B X (A ⊗ B) ((ihom A).obj X) (𝟙 _) (𝟙 _) rPX rBM ≫
        replacementHomComparison F B ((ihom A).obj X) (Iso.refl _) rAX rBM ≫
        (ihom (F.obj B)).map (replacementHomComparison F A X (Iso.refl _) (Iso.refl _) rAX) =
      replacementHomComparison F (A ⊗ B) X (Iso.refl _) (Iso.refl _) rPX ≫
        (pre (prodComparisonIso F A B).inv).app (F.obj X) ≫
          (ihomCurryIso (F.obj A) (F.obj B) (F.obj X)).hom := by
  dsimp only
  have hProduct :
      F.map (𝟙 (A ⊗ B)) ≫ (Iso.refl (F.obj (A ⊗ B))).hom ≫
          (prodComparisonIso F A B).hom =
        prodComparison F A B ≫ ((Iso.refl (F.obj A)).hom ⊗ₘ (Iso.refl (F.obj B)).hom) := by
    simp only [Functor.map_id, Iso.refl_hom, prodComparisonIso_hom,
      tensorHom_id, Category.id_comp, Category.comp_id]
  have hInner : F.map (𝟙 ((ihom A).obj X)) ≫
      (λ_ (F.obj ((ihom A).obj X))).inv = (λ_ (F.obj ((ihom A).obj X))).inv := by
    simp only [Functor.map_id, Category.id_comp]
  exact replacementCurrying_comparison F A B X (A ⊗ B) ((ihom A).obj X)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (λ_ _).symm
    (prodComparisonIso F A B) (𝟙 _) (𝟙 _)
    (λ_ _).symm (λ_ _).symm (λ_ _).symm hProduct hInner

variable {E : Type uE} [Category.{vE} E] [CartesianMonoidalCategory E] [MonoidalClosed E]

example (G : D ⥤ E) [PreservesFiniteProducts G] (A B : C) :
    (comparison (F ⋙ G) A).app B =
      G.map ((comparison F A).app B) ≫ (comparison G (F.obj A)).app (F.obj B) :=
  comparison_comp F G A B

example (e : C ≌ D) (A X : C) :
    ((equivalenceBifunctorIso e).hom.app (Opposite.op A)).app X =
      (equivalenceComparisonIso e A X).hom := by
  rw [equivalenceBifunctorIso_hom_app, equivalenceComparisonIso_hom]

end FunctorComparison

section ClosedModels

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]

-- Extend the original independent-index model with its right unit and evaluation laws.
example {I : Type w} (Family : I → V) (i j : I) :
    (ρ_ (IsoHomIndependentUniverses.unitHomObject Family i j)).inv ≫
        IsoHomIndependentUniverses.unitHomObject Family i j ◁
          IsoHomIndependentUniverses.unitHomIdentity Family j ≫
        IsoHomIndependentUniverses.unitHomComposition Family i j j =
      𝟙 (IsoHomIndependentUniverses.unitHomObject Family i j) :=
  IsoHomOperations.composition_identity Family
    (IsoHomIndependentUniverses.unitHomObject Family)
    (IsoHomIndependentUniverses.unitHomComparison Family) i j

example {I : Type w} (Family : I → V) (i j k : I) :
    Family i ◁ IsoHomIndependentUniverses.unitHomComposition Family i j k ≫
        IsoHomOperations.evaluation Family (IsoHomIndependentUniverses.unitHomObject Family)
          (IsoHomIndependentUniverses.unitHomComparison Family) i k =
      (α_ (Family i) (IsoHomIndependentUniverses.unitHomObject Family i j)
        (IsoHomIndependentUniverses.unitHomObject Family j k)).inv ≫
        IsoHomOperations.evaluation Family (IsoHomIndependentUniverses.unitHomObject Family)
          (IsoHomIndependentUniverses.unitHomComparison Family) i j ▷
          IsoHomIndependentUniverses.unitHomObject Family j k ≫
        IsoHomOperations.evaluation Family (IsoHomIndependentUniverses.unitHomObject Family)
          (IsoHomIndependentUniverses.unitHomComparison Family) j k :=
  IsoHomOperations.composition_evaluation Family
    (IsoHomIndependentUniverses.unitHomObject Family)
    (IsoHomIndependentUniverses.unitHomComparison Family) i j k

example (A B X K : V) :
    let P := (A ⊗ B) ⊗ 𝟙_ V
    let HAX := 𝟙_ V ⊗ (ihom A).obj X
    let HPX := (ihom P).obj X ⊗ 𝟙_ V
    let HBM := 𝟙_ V ⊗ (ihom B).obj HAX
    let p : P ≅ A ⊗ B := ρ_ (A ⊗ B)
    let a : HAX ≅ (ihom A).obj X := λ_ _
    let r : HPX ≅ (ihom P).obj X := ρ_ _
    let b : HBM ≅ (ihom B).obj HAX := λ_ _
    ∀ g : K ⟶ HPX,
      A ◁ (B ◁ (g ≫ (IsoHomCurrying.curryingIso A B P X HAX HPX HBM p a r b).hom) ≫
          (B ◁ b.hom ≫ (ihom.ev B).app HAX)) ≫
          (A ◁ a.hom ≫ (ihom.ev A).app X) =
        (α_ A B K).inv ≫ p.inv ▷ K ≫ P ◁ g ≫
          (P ◁ r.hom ≫ (ihom.ev P).app X) := by
  dsimp only
  intro g
  exact IsoHomCurrying.curryingIso_evaluation _ _ _ _ _ _ _ _ _ _ _ K g

-- The comparison square is constructed on changed Hom carriers from arbitrary endpoint maps.
example {A A' B B' : V} (a : A' ⟶ A) (b : B ⟶ B') :
    A' ◁ ((λ_ ((ihom A).obj B)).hom ≫ (pre a).app B ≫ (ihom A').map b ≫
        (λ_ ((ihom A').obj B')).inv) ≫
        (A' ◁ (λ_ ((ihom A').obj B')).hom ≫ (ihom.ev A').app B') =
      a ▷ (𝟙_ V ⊗ (ihom A).obj B) ≫
        (A ◁ (λ_ ((ihom A).obj B)).hom ≫ (ihom.ev A).app B) ≫ b := by
  apply evaluation_natural_of_comparison
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

example (A B P X : V) (s : B ≅ P) :
    (((pre (λ_ A).hom).app B ≫ (ihom (𝟙_ V ⊗ A)).map (λ_ B).inv) ⊗ₘ
        ((pre ((λ_ B).hom ≫ s.hom)).app X ≫
          (ihom (𝟙_ V ⊗ B)).map (ρ_ X).inv)) ≫
        MonoidalClosed.comp (𝟙_ V ⊗ A) (𝟙_ V ⊗ B) (X ⊗ 𝟙_ V) =
      (ihom A).obj B ◁ (pre s.hom).app X ≫ MonoidalClosed.comp A B X ≫
        (pre (λ_ A).hom).app X ≫ (ihom (𝟙_ V ⊗ A)).map (ρ_ X).inv := by
  simpa only [Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    Iso.inv_hom_id_assoc] using
    composition_mixedParameterIsos A B P X (𝟙_ V ⊗ A) (𝟙_ V ⊗ B) (X ⊗ 𝟙_ V)
      (λ_ A).symm (λ_ B).symm (s.symm ≪≫ (λ_ B).symm) (ρ_ X).symm

example [BraidedCategory V] (M K X : V) {P : V}
    (g : P ⟶ (ihom M).obj ((ihom K).obj X)) :
    uncurry (uncurry (g ≫ (scalarOperatorInterchangeNatIso M K).hom.app X)) =
      uncurry (uncurry (g ≫ (ihomInterchange K M).hom.app X)) := by
  rw [scalarOperatorInterchange_uncurry, ihomInterchange_hom_uncurry]

open CategoryTheory.MonoidalOpposite in
example [BraidedCategory V] (X Y : V) :
    letI : MonoidalClosed Vᴹᵒᵖ := MonoidalOpposite.monoidalClosedOpposite (C := V)
    ((ihom.ev (MonoidalOpposite.mop X)).app (MonoidalOpposite.mop Y)).unmop =
      (β_ X ((ihom X).obj Y)).inv ≫ (ihom.ev X).app Y := by
  simpa only [MonoidalOpposite.originalRightTensorAdjunction_counit] using
    MonoidalOpposite.monoidalClosedOpposite_counit X Y

end ClosedModels

section ParameterChanges

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [MonoidalClosed V]

example {A A' B B' X X' : V} (a : A' ⟶ A) (b : B' ⟶ B) (x : X ⟶ X') :
    (pre (a ⊗ₘ b)).app X ≫ (ihom (A' ⊗ B')).map x ≫ (ihomCurryIso A' B' X').hom =
      (ihomCurryIso A B X).hom ≫ (pre b).app ((ihom A).obj X) ≫
        (ihom B').map ((pre a).app X ≫ (ihom A').map x) :=
  MonoidalClosedComparison.currying_map a b x

example (A B X : V) :
    (ihomCurryIso A B X).hom ≫ (pre (ρ_ B).hom).app ((ihom A).obj X) ≫
        (ihom (B ⊗ 𝟙_ V)).map ((pre (λ_ A).hom).app X) ≫
        (ihom (B ⊗ 𝟙_ V)).map ((ihom (𝟙_ V ⊗ A)).map (λ_ X).inv) =
      (pre ((λ_ A).hom ⊗ₘ (ρ_ B).hom)).app X ≫
        (ihom ((𝟙_ V ⊗ A) ⊗ (B ⊗ 𝟙_ V))).map (λ_ X).inv ≫
          (ihomCurryIso (𝟙_ V ⊗ A) (B ⊗ 𝟙_ V) (𝟙_ V ⊗ X)).hom :=
  MonoidalClosedComparison.currying_isoConjugate (λ_ A).symm (ρ_ B).symm (λ_ X).symm

variable {E : Type uE} [Category.{vE} E]

example {P Q R S : E ⥤ V} (a : P ≅ Q) (b : R ≅ S) (A X : E) :
    ((mixedParameterBifunctorIso a b).hom.app (Opposite.op A)).app X =
      (pre (a.inv.app A)).app (R.obj X) ≫ (ihom (Q.obj A)).map (b.hom.app X) :=
  mixedParameterBifunctorIso_hom_app a b A X

example {P Q : E ⥤ V} (a : P ≅ Q) (A X : E) :
    ((parameterBifunctorIso a).hom.app (Opposite.op A)).app X =
      ((mixedParameterBifunctorIso a a).hom.app (Opposite.op A)).app X := by
  rw [parameterBifunctorIso_hom_app, mixedParameterBifunctorIso_hom_app]

end ParameterChanges

section Coefficients

open CategoryTheory.MonoidalCategory.CoefficientShuffle

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]

example {M M' A A' H H' : V} (m : M ⟶ M') (a : A ⟶ A') (h : H ⟶ H') :
    m ▷ (A ⊗ H) ≫ M' ◁ (a ▷ H) ≫ M' ◁ (A' ◁ h) ≫ map M' A' H' =
      map M A H ≫ A ◁ (m ▷ H) ≫ a ▷ (M' ⊗ H) ≫ A' ◁ (M' ◁ h) := by
  rw [naturality_third]
  slice_lhs 2 3 => rw [naturality_second]
  slice_lhs 1 2 => rw [naturality_first]

example [MonoidalClosed V] (A X Y : V) (g : A ⊗ X ⟶ Y) :
    curry (map (𝟙_ V) A ((ihom (𝟙_ V)).obj X) ≫
        A ◁ (ihom.ev (𝟙_ V)).app X ≫ g) ≫ unitNatIso.inv.app Y =
      A ◁ unitNatIso.inv.app X ≫ g :=
  UnitCotensorAction.unitAction_post A X Y g

end Coefficients

section IndividualClosedness

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

example [Closed (𝟙_ V)] {X Y : V} (g : X ⟶ (ihom (𝟙_ V)).obj Y) :
    g ≫ (unitIsoSelf (X := Y)).hom = (λ_ X).inv ≫ uncurry g := by
  fail_if_success haveI : MonoidalClosed V := by infer_instance
  exact UnitEvaluation.map g

example [BraidedCategory V] (A B : V) [Closed A] [Closed B] {P X : V}
    (g : P ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry (uncurry (g ≫ (ihomInterchange A B).hom.app X)) =
      (α_ B A P).inv ≫ (β_ A B).inv ▷ P ≫ (α_ A B P).hom ≫
        uncurry (uncurry g) := by
  fail_if_success haveI : MonoidalClosed V := by infer_instance
  exact ihomInterchange_hom_uncurry A B g

end IndividualClosedness

end MathlibExtTest.ClosedImportIntegrity
