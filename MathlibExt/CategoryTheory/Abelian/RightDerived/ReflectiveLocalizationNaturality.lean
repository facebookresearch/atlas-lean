/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalization
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Coefficient diagrams under an exact reflective localization

An arbitrary diagram of additive coefficient functors has an actual diagram of
ordinary derived functors after a target functor. Its maps are the native
derived coefficient maps, so identities, compositions and coefficient squares
remain part of the data. Homology-preserving postcomposition identifies this
diagram with derivation of the mapped coefficient diagram.

For an exact reflector `L` with fully faithful right adjoint `R`, the existing
derived original-unit comparison is natural in every coefficient transformation.
It therefore gives an isomorphism of entire localized coefficient diagrams,
including their maps. The same comparison transports arrow-isomorphism-invariant
morphism properties and the support, uniform upper bounds and exact dimension
of the diagram-valued family. Faithfulness of `L` and exactness of `R` are not
required. The coefficient indexing category and all three abelian categories
have independent universes.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uJ vJ uC vC uE vE uD vD

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- Derive every coefficient functor in a diagram and apply the actual target
functor. The diagram maps are the mapped native derived coefficient maps. -/
def rightDerivedMappedDiagram (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (L : E ⥤ D) (n : ℕ) : J ⥤ (C ⥤ D) where
  obj j := (Φ.obj j).rightDerived n ⋙ L
  map f := whiskerRight (NatTrans.rightDerived (Φ.map f) n) L
  map_id j := by simp
  map_comp f g := by simp

/-- The existing homology comparison gives an isomorphism of complete
coefficient diagrams, including the original derived coefficient maps. -/
def rightDerivedMappedDiagramPostcompositionIso (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (L : E ⥤ D) [L.Additive] [L.PreservesHomology]
    (n : ℕ) :
  letI : ∀ j : J, ((Φ ⋙ (whiskeringRight C E D).obj L).obj j).Additive := by
    intro j
    change (Φ.obj j ⋙ L).Additive
    infer_instance
  (Φ ⋙ (whiskeringRight C E D).obj L).rightDerivedMappedDiagram (𝟭 D) n ≅
    Φ.rightDerivedMappedDiagram L n := by
  letI : ∀ j : J, ((Φ ⋙ (whiskeringRight C E D).obj L).obj j).Additive := by
    intro j
    change (Φ.obj j ⋙ L).Additive
    infer_instance
  exact NatIso.ofComponents (fun j => (Φ.obj j).rightDerivedCompIso L n) (by
    intro j j' f
    exact rightDerivedCompIso_hom_naturality_coefficient
      (Φ.obj j) (Φ.obj j') (Φ.map f) L n)

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : E ⥤ D} {R : D ⥤ E} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [R.Full] [R.Faithful] (adj : L ⊣ R)

include adj

/-- The canonical isomorphism obtained from the existing derived map of the
original localization unit. Its forward map is that same mapped derived map. -/
def rightDerivedLocalizedUnitIso (F : C ⥤ E) [F.Additive] (n : ℕ) :
    F.rightDerived n ⋙ L ≅ (F ⋙ (L ⋙ R)).rightDerived n ⋙ L := by
  letI : IsIso (whiskerRight (NatTrans.rightDerived (whiskerLeft F adj.unit) n) L) :=
    adj.rightDerived_localization_unit_isIso F n
  exact asIso (whiskerRight (NatTrans.rightDerived (whiskerLeft F adj.unit) n) L)

/-- The forward localized unit comparison commutes with an arbitrary additive
coefficient transformation, using the original adjunction-unit square. -/
@[reassoc]
theorem rightDerivedLocalizedUnitIso_hom_naturality
    (F F' : C ⥤ E) [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) :
    (adj.rightDerivedLocalizedUnitIso F n).hom ≫
        whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L =
      whiskerRight (NatTrans.rightDerived α n) L ≫
        (adj.rightDerivedLocalizedUnitIso F' n).hom := by
  have hu : whiskerLeft F adj.unit ≫ whiskerRight α (L ⋙ R) =
      α ≫ whiskerLeft F' adj.unit :=
    Functor.whiskerLeft_comp_whiskerRight α adj.unit
  have hd : NatTrans.rightDerived (whiskerLeft F adj.unit) n ≫
      NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n =
      NatTrans.rightDerived α n ≫
        NatTrans.rightDerived (whiskerLeft F' adj.unit) n := by
    simpa only [NatTrans.rightDerived_comp] using
      congrArg (fun β : F ⟶ F' ⋙ (L ⋙ R) => NatTrans.rightDerived β n) hu
  ext X
  change L.map ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X) ≫
      L.map ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X) =
      L.map ((NatTrans.rightDerived α n).app X) ≫
        L.map ((NatTrans.rightDerived (whiskerLeft F' adj.unit) n).app X)
  rw [← L.map_comp, ← L.map_comp]
  exact congrArg L.map (NatTrans.congr_app hd X)

/-- The inverse comparison retains the same coefficient square; it does not
choose an unrelated inverse map on derived objects. -/
@[reassoc]
theorem rightDerivedLocalizedUnitIso_inv_naturality
    (F F' : C ⥤ E) [F.Additive] [F'.Additive] (α : F ⟶ F') (n : ℕ) :
    whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L ≫
        (adj.rightDerivedLocalizedUnitIso F' n).inv =
      (adj.rightDerivedLocalizedUnitIso F n).inv ≫
        whiskerRight (NatTrans.rightDerived α n) L := by
  apply (cancel_mono (adj.rightDerivedLocalizedUnitIso F' n).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← adj.rightDerivedLocalizedUnitIso_hom_naturality F F' α n]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Any arrow-isomorphism-invariant property of the localized derived
coefficient map is unchanged after reflecting the coefficient functors. -/
theorem rightDerived_localized_coefficient_property_iff
    (F F' : C ⥤ E) [F.Additive] [F'.Additive] (α : F ⟶ F')
    (P : MorphismProperty D) [P.RespectsIso] (n : ℕ) (X : C) :
    P (L.map ((NatTrans.rightDerived α n).app X)) ↔
      P (L.map ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)) :=
  P.arrow_mk_iso_iff (Arrow.isoMk
    ((adj.rightDerivedLocalizedUnitIso F n).app X)
    ((adj.rightDerivedLocalizedUnitIso F' n).app X)
    (NatTrans.congr_app
      (adj.rightDerivedLocalizedUnitIso_hom_naturality F F' α n) X))

/-- The original localization unit gives an isomorphism of entire localized
derived coefficient diagrams, with the computed coefficient maps. -/
def rightDerivedLocalizedUnitDiagramIso (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (n : ℕ) :
  letI : ∀ j : J,
      ((Φ ⋙ (whiskeringRight C E E).obj (L ⋙ R)).obj j).Additive := by
    intro j
    change (Φ.obj j ⋙ (L ⋙ R)).Additive
    infer_instance
  Φ.rightDerivedMappedDiagram L n ≅
    (Φ ⋙ (whiskeringRight C E E).obj (L ⋙ R)).rightDerivedMappedDiagram L n := by
  letI : ∀ j : J,
      ((Φ ⋙ (whiskeringRight C E E).obj (L ⋙ R)).obj j).Additive := by
    intro j
    change (Φ.obj j ⋙ (L ⋙ R)).Additive
    infer_instance
  exact NatIso.ofComponents (fun j => adj.rightDerivedLocalizedUnitIso (Φ.obj j) n) (by
    intro j j' f
    exact (adj.rightDerivedLocalizedUnitIso_hom_naturality
      (Φ.obj j) (Φ.obj j') (Φ.map f) n).symm)

/-- Support and all uniform dimension bounds transport through the same
isomorphism of coefficient diagrams. A nonzero witness is a nonzero functor
at an actual coefficient node, so the entire coefficient diagram is retained. -/
theorem rightDerivedLocalizedDiagram_support_dimension_transport
    (Φ : J ⥤ (C ⥤ E)) [∀ j, (Φ.obj j).Additive] :
  letI : ∀ j : J,
      ((Φ ⋙ (whiskeringRight C E E).obj (L ⋙ R)).obj j).Additive := by
    intro j
    change (Φ.obj j ⋙ (L ⋙ R)).Additive
    infer_instance
  FunctorFamily.support (fun n => Φ.rightDerivedMappedDiagram L n) =
      FunctorFamily.support
        (fun n =>
          (Φ ⋙ (whiskeringRight C E E).obj (L ⋙ R)).rightDerivedMappedDiagram L n) ∧
    ∀ d : ℕ,
      (FunctorFamily.VanishesAbove (fun n => Φ.rightDerivedMappedDiagram L n) d ↔
        FunctorFamily.VanishesAbove
          (fun n =>
            (Φ ⋙ (whiskeringRight C E E).obj (L ⋙ R)).rightDerivedMappedDiagram L n) d) ∧
      (FunctorFamily.HasDimension (fun n => Φ.rightDerivedMappedDiagram L n) d ↔
        FunctorFamily.HasDimension
          (fun n =>
            (Φ ⋙ (whiskeringRight C E E).obj (L ⋙ R)).rightDerivedMappedDiagram L n) d) := by
  letI : ∀ j : J,
      ((Φ ⋙ (whiskeringRight C E E).obj (L ⋙ R)).obj j).Additive := by
    intro j
    change (Φ.obj j ⋙ (L ⋙ R)).Additive
    infer_instance
  refine ⟨FunctorFamily.support_natIso
    (fun n => adj.rightDerivedLocalizedUnitDiagramIso Φ n), ?_⟩
  intro d
  exact ⟨FunctorFamily.vanishesAbove_natIso_iff
      (fun n => adj.rightDerivedLocalizedUnitDiagramIso Φ n) d,
    FunctorFamily.hasDimension_natIso_iff
      (fun n => adj.rightDerivedLocalizedUnitDiagramIso Φ n) d⟩

end CategoryTheory.Adjunction
