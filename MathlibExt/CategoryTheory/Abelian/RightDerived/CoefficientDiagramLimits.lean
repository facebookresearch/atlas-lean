/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveLocalizationNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Limits of ordinary derived coefficient diagrams

The native limit of an actual derived coefficient diagram retains its maps.
If a target functor preserves homology and the specified indexing limits,
mapping this limit agrees with the limit of the derived mapped coefficients.
The comparison commutes with arbitrary natural transformations of the target
functors and retains the original limit projections.

For a reflective exact localization, the existing original-unit isomorphism
of coefficient diagrams also induces an isomorphism of their limits. Support
and dimension are transported between these actual limit-valued families.
The target's preservation of the indexing shape is explicit; for products,
take a discrete indexing category. No commutation of right derivation with a
coefficient limit, faithfulness of the reflector, or exactness of its inclusion
is asserted or used.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uE vE uD vD

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]

local instance coefficientPostcomposition_additive
    (Φ : J ⥤ (C ⥤ E)) [∀ j, (Φ.obj j).Additive]
    (G : E ⥤ D) [G.Additive] (j : J) :
    ((Φ ⋙ (Functor.whiskeringRight C E D).obj G).obj j).Additive := by
  change (Φ.obj j ⋙ G).Additive
  infer_instance

/-- A transformation of coefficient diagrams induces the native derived map
at every node, followed by the actual target functor. -/
def rightDerivedMappedDiagramMap (Φ Ψ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] [∀ j, (Ψ.obj j).Additive] (τ : Φ ⟶ Ψ)
    (G : E ⥤ D) (n : ℕ) :
    Φ.rightDerivedMappedDiagram G n ⟶ Ψ.rightDerivedMappedDiagram G n where
  app j := Functor.whiskerRight (NatTrans.rightDerived (τ.app j) n) G
  naturality {j j'} f := by
    change Functor.whiskerRight (NatTrans.rightDerived (Φ.map f) n) G ≫
        Functor.whiskerRight (NatTrans.rightDerived (τ.app j') n) G =
      Functor.whiskerRight (NatTrans.rightDerived (τ.app j) n) G ≫
        Functor.whiskerRight (NatTrans.rightDerived (Ψ.map f) n) G
    simpa only [NatTrans.rightDerived_comp, Functor.whiskerRight_comp] using
      congrArg (fun γ : Φ.obj j ⟶ Ψ.obj j' =>
        Functor.whiskerRight (NatTrans.rightDerived γ n) G) (τ.naturality f)

/-- A target transformation acts on the same derived coefficient diagram
through its actual components on the ordinary derived objects. -/
def rightDerivedMappedDiagramTargetMap (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] {G H : E ⥤ D} (β : G ⟶ H) (n : ℕ) :
    Φ.rightDerivedMappedDiagram G n ⟶ Φ.rightDerivedMappedDiagram H n where
  app j := Functor.whiskerLeft ((Φ.obj j).rightDerived n) β
  naturality {j j'} f :=
    (Functor.whiskerLeft_comp_whiskerRight (NatTrans.rightDerived (Φ.map f) n) β).symm

/-- The actual postcomposition diagram comparison retains target coefficient
naturality before any limit is taken. -/
@[reassoc]
theorem rightDerivedMappedDiagramPostcompositionIso_target_naturality
    (Φ : J ⥤ (C ⥤ E)) [∀ j, (Φ.obj j).Additive] (G H : E ⥤ D)
    [G.Additive] [H.Additive] [G.PreservesHomology] [H.PreservesHomology]
    (β : G ⟶ H) (n : ℕ) :
    rightDerivedMappedDiagramMap
        (Φ ⋙ (Functor.whiskeringRight C E D).obj G) (Φ ⋙ (Functor.whiskeringRight C E D).obj H)
        (Functor.whiskerLeft Φ ((Functor.whiskeringRight C E D).map β)) (𝟭 D) n ≫
        (rightDerivedMappedDiagramPostcompositionIso Φ H n).hom =
      (rightDerivedMappedDiagramPostcompositionIso Φ G n).hom ≫
        rightDerivedMappedDiagramTargetMap Φ β n := by
  ext j X
  change (NatTrans.rightDerived (Functor.whiskerLeft (Φ.obj j) β) n).app X ≫
      ((Φ.obj j).rightDerivedCompIso H n).hom.app X =
    ((Φ.obj j).rightDerivedCompIso G n).hom.app X ≫
      β.app (((Φ.obj j).rightDerived n).obj X)
  exact rightDerivedCompIso_hom_naturality_target_app (Φ.obj j) G H β n X

section Limits

variable [HasLimitsOfShape J E] [HasLimitsOfShape J D]

private theorem coefficientWhiskering_preservesShape (G : E ⥤ D)
    [PreservesLimitsOfShape J G] :
    PreservesLimitsOfShape J ((Functor.whiskeringRight C E D).obj G) :=
  preservesLimitsOfShape_of_evaluation _ J (fun X => by
    change PreservesLimitsOfShape J (((evaluation C E).obj X) ⋙ G)
    infer_instance)

/-- The native preservation isomorphism for the limit of the already-derived
coefficient diagram. Only preservation of this indexing shape is required. -/
def rightDerivedMappedDiagramLimitIso (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (G : E ⥤ D) [PreservesLimitsOfShape J G] (n : ℕ) :
    limit (Φ.rightDerivedMappedDiagram (𝟭 E) n) ⋙ G ≅
      limit (Φ.rightDerivedMappedDiagram G n) := by
  letI : PreservesLimitsOfShape J ((Functor.whiskeringRight C E D).obj G) := by
    exact coefficientWhiskering_preservesShape G
  exact preservesLimitIso ((Functor.whiskeringRight C E D).obj G)
    (Φ.rightDerivedMappedDiagram (𝟭 E) n)

/-- Every original limit projection is retained by the mapped-diagram comparison. -/
@[reassoc]
theorem rightDerivedMappedDiagramLimitIso_hom_π (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (G : E ⥤ D) [PreservesLimitsOfShape J G] (n : ℕ) (j : J) :
    (rightDerivedMappedDiagramLimitIso Φ G n).hom ≫
        limit.π (Φ.rightDerivedMappedDiagram G n) j =
      Functor.whiskerRight (limit.π (Φ.rightDerivedMappedDiagram (𝟭 E) n) j) G := by
  letI : PreservesLimitsOfShape J ((Functor.whiskeringRight C E D).obj G) := by
    exact coefficientWhiskering_preservesShape G
  exact preservesLimitIso_hom_π ((Functor.whiskeringRight C E D).obj G)
    (Φ.rightDerivedMappedDiagram (𝟭 E) n) j

/-- Mapping the limit comparison is natural in an arbitrary target transformation. -/
@[reassoc]
theorem rightDerivedMappedDiagramLimitIso_naturality (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (G H : E ⥤ D)
    [PreservesLimitsOfShape J G] [PreservesLimitsOfShape J H] (β : G ⟶ H) (n : ℕ) :
    Functor.whiskerLeft (limit (Φ.rightDerivedMappedDiagram (𝟭 E) n)) β ≫
        (rightDerivedMappedDiagramLimitIso Φ H n).hom =
      (rightDerivedMappedDiagramLimitIso Φ G n).hom ≫
        lim.map (rightDerivedMappedDiagramTargetMap Φ β n) := by
  apply limit.hom_ext
  intro j
  apply NatTrans.ext
  funext X
  let T := Φ.rightDerivedMappedDiagram (𝟭 E) n
  let TG := Φ.rightDerivedMappedDiagram G n
  let TH := Φ.rightDerivedMappedDiagram H n
  let p : (limit T).obj X ⟶ (T.obj j).obj X := (limit.π T j).app X
  let pG : (limit TG).obj X ⟶ G.obj ((T.obj j).obj X) := (limit.π TG j).app X
  let pH : (limit TH).obj X ⟶ H.obj ((T.obj j).obj X) := (limit.π TH j).app X
  let vG : G.obj ((limit T).obj X) ⟶ (limit TG).obj X :=
    (rightDerivedMappedDiagramLimitIso Φ G n).hom.app X
  let vH : H.obj ((limit T).obj X) ⟶ (limit TH).obj X :=
    (rightDerivedMappedDiagramLimitIso Φ H n).hom.app X
  let m : (limit TG).obj X ⟶ (limit TH).obj X :=
    (lim.map (rightDerivedMappedDiagramTargetMap Φ β n)).app X
  have hG : vG ≫ pG = G.map p := by
    have h := NatTrans.congr_app (rightDerivedMappedDiagramLimitIso_hom_π Φ G n j) X
    change vG ≫ pG = G.map p at h
    exact h
  have hH : vH ≫ pH = H.map p := by
    have h := NatTrans.congr_app (rightDerivedMappedDiagramLimitIso_hom_π Φ H n j) X
    change vH ≫ pH = H.map p at h
    exact h
  have hm : m ≫ pH = pG ≫ β.app ((T.obj j).obj X) := by
    have h := NatTrans.congr_app
      (limit.map_π (rightDerivedMappedDiagramTargetMap Φ β n) j) X
    change m ≫ pH = pG ≫ β.app ((T.obj j).obj X) at h
    exact h
  change (β.app ((limit T).obj X) ≫ vH) ≫ pH = (vG ≫ m) ≫ pH
  calc
    (β.app ((limit T).obj X) ≫ vH) ≫ pH =
        β.app ((limit T).obj X) ≫ H.map p :=
      (Category.assoc _ _ _).trans (congrArg (fun f => β.app ((limit T).obj X) ≫ f) hH)
    _ = G.map p ≫ β.app ((T.obj j).obj X) := (β.naturality p).symm
    _ = (vG ≫ pG) ≫ β.app ((T.obj j).obj X) :=
      congrArg (fun f => f ≫ β.app ((T.obj j).obj X)) hG.symm
    _ = vG ≫ (pG ≫ β.app ((T.obj j).obj X)) := Category.assoc _ _ _
    _ = vG ≫ (m ≫ pH) := congrArg (fun f => vG ≫ f) hm.symm
    _ = (vG ≫ m) ≫ pH := (Category.assoc _ _ _).symm

/-- Mapping the limit of ordinary derived coefficients agrees with the limit
of derived mapped coefficients, using the two existing native comparisons. -/
def rightDerivedPostcompositionLimitIso (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (G : E ⥤ D) [G.Additive] [G.PreservesHomology]
    [PreservesLimitsOfShape J G] (n : ℕ) :
    limit (Φ.rightDerivedMappedDiagram (𝟭 E) n) ⋙ G ≅
      limit ((Φ ⋙ (Functor.whiskeringRight C E D).obj G).rightDerivedMappedDiagram (𝟭 D) n) :=
  rightDerivedMappedDiagramLimitIso Φ G n ≪≫
    (lim.mapIso (rightDerivedMappedDiagramPostcompositionIso Φ G n)).symm

/-- The limit-valued derived comparison commutes with the actual derived
target transformation, with no preservation assumption on right derivation. -/
@[reassoc]
theorem rightDerivedPostcompositionLimitIso_naturality (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (G H : E ⥤ D)
    [G.Additive] [H.Additive] [G.PreservesHomology] [H.PreservesHomology]
    [PreservesLimitsOfShape J G] [PreservesLimitsOfShape J H] (β : G ⟶ H) (n : ℕ) :
    Functor.whiskerLeft (limit (Φ.rightDerivedMappedDiagram (𝟭 E) n)) β ≫
        (rightDerivedPostcompositionLimitIso Φ H n).hom =
      (rightDerivedPostcompositionLimitIso Φ G n).hom ≫
        lim.map (rightDerivedMappedDiagramMap
          (Φ ⋙ (Functor.whiskeringRight C E D).obj G) (Φ ⋙ (Functor.whiskeringRight C E D).obj H)
          (Functor.whiskerLeft Φ ((Functor.whiskeringRight C E D).map β)) (𝟭 D) n) := by
  let iG := lim.mapIso (rightDerivedMappedDiagramPostcompositionIso Φ G n)
  let iH := lim.mapIso (rightDerivedMappedDiagramPostcompositionIso Φ H n)
  have hi : lim.map (rightDerivedMappedDiagramMap
      (Φ ⋙ (Functor.whiskeringRight C E D).obj G) (Φ ⋙ (Functor.whiskeringRight C E D).obj H)
      (Functor.whiskerLeft Φ ((Functor.whiskeringRight C E D).map β)) (𝟭 D) n) ≫ iH.hom =
      iG.hom ≫ lim.map (rightDerivedMappedDiagramTargetMap Φ β n) := by
    change lim.map _ ≫ lim.map _ = lim.map _ ≫ lim.map _
    rw [← lim.map_comp, ← lim.map_comp]
    exact congrArg (fun γ => lim.map γ)
      (rightDerivedMappedDiagramPostcompositionIso_target_naturality Φ G H β n)
  apply (cancel_mono iH.hom).mp
  change (Functor.whiskerLeft (limit (Φ.rightDerivedMappedDiagram (𝟭 E) n)) β ≫
      ((rightDerivedMappedDiagramLimitIso Φ H n).hom ≫ iH.inv)) ≫ iH.hom =
      (((rightDerivedMappedDiagramLimitIso Φ G n).hom ≫ iG.inv) ≫ _) ≫ iH.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hi, Iso.inv_hom_id_assoc]
  exact rightDerivedMappedDiagramLimitIso_naturality Φ G H β n

end Limits

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasLimitsOfShape J D]
  {L : E ⥤ D} {R : D ⥤ E} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [R.Full] [R.Faithful] (adj : L ⊣ R)

include adj

local instance localizedCoefficient_additive (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (j : J) :
    ((Φ ⋙ (Functor.whiskeringRight C E E).obj (L ⋙ R)).obj j).Additive := by
  change (Φ.obj j ⋙ (L ⋙ R)).Additive
  infer_instance

/-- The original unit of coefficient diagrams induces the canonical limit Iso.
Limits are taken after localization; no preservation of those limits by L is needed. -/
def rightDerivedLocalizedLimitUnitIso (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (n : ℕ) :
    limit (Φ.rightDerivedMappedDiagram L n) ≅
      limit ((Φ ⋙ (Functor.whiskeringRight C E E).obj (L ⋙ R)).rightDerivedMappedDiagram L n) :=
  lim.mapIso (adj.rightDerivedLocalizedUnitDiagramIso Φ n)

/-- The limit comparison retains each original localized derived-unit projection. -/
@[reassoc]
theorem rightDerivedLocalizedLimitUnitIso_hom_π (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (n : ℕ) (j : J) :
    (adj.rightDerivedLocalizedLimitUnitIso Φ n).hom ≫
        limit.π
          ((Φ ⋙ (Functor.whiskeringRight C E E).obj (L ⋙ R)).rightDerivedMappedDiagram L n) j =
      limit.π (Φ.rightDerivedMappedDiagram L n) j ≫
        (adj.rightDerivedLocalizedUnitIso (Φ.obj j) n).hom :=
  limMap_π (adj.rightDerivedLocalizedUnitDiagramIso Φ n).hom j

/-- The limit of the original unit comparison retains an arbitrary
transformation of entire coefficient diagrams, through the same derived maps. -/
@[reassoc]
theorem rightDerivedLocalizedLimitUnitIso_naturality
    (Φ Ψ : J ⥤ (C ⥤ E)) [∀ j, (Φ.obj j).Additive] [∀ j, (Ψ.obj j).Additive]
    (τ : Φ ⟶ Ψ) (n : ℕ) :
    lim.map (Φ.rightDerivedMappedDiagramMap Ψ τ L n) ≫
        (adj.rightDerivedLocalizedLimitUnitIso Ψ n).hom =
      (adj.rightDerivedLocalizedLimitUnitIso Φ n).hom ≫
        lim.map
          ((Φ ⋙ (Functor.whiskeringRight C E E).obj
            (L ⋙ R)).rightDerivedMappedDiagramMap
              (Ψ ⋙ (Functor.whiskeringRight C E E).obj (L ⋙ R))
              (Functor.whiskerRight τ ((Functor.whiskeringRight C E E).obj (L ⋙ R))) L n) := by
  have hd : Φ.rightDerivedMappedDiagramMap Ψ τ L n ≫
      (adj.rightDerivedLocalizedUnitDiagramIso Ψ n).hom =
      (adj.rightDerivedLocalizedUnitDiagramIso Φ n).hom ≫
        (Φ ⋙ (Functor.whiskeringRight C E E).obj
          (L ⋙ R)).rightDerivedMappedDiagramMap
            (Ψ ⋙ (Functor.whiskeringRight C E E).obj (L ⋙ R))
            (Functor.whiskerRight τ ((Functor.whiskeringRight C E E).obj (L ⋙ R))) L n := by
    apply NatTrans.ext
    funext j
    exact (adj.rightDerivedLocalizedUnitIso_hom_naturality
      (Φ.obj j) (Ψ.obj j) (τ.app j) n).symm
  change lim.map _ ≫ lim.map _ = lim.map _ ≫ lim.map _
  rw [← lim.map_comp, ← lim.map_comp]
  exact congrArg (fun γ => lim.map γ) hd

/-- Support, uniform upper bounds and exact dimension agree for limits of the
two original-unit coefficient diagrams, including discrete products. -/
theorem rightDerivedLocalizedLimit_support_dimension_transport
    (Φ : J ⥤ (C ⥤ E)) [∀ j, (Φ.obj j).Additive] :
    FunctorFamily.support (fun n => limit (Φ.rightDerivedMappedDiagram L n)) =
        FunctorFamily.support (fun n =>
          limit ((Φ ⋙ (Functor.whiskeringRight C E E).obj (L ⋙ R)).rightDerivedMappedDiagram L n)) ∧
      ∀ d : ℕ,
        (FunctorFamily.VanishesAbove (fun n => limit (Φ.rightDerivedMappedDiagram L n)) d ↔
          FunctorFamily.VanishesAbove (fun n =>
            limit ((Φ ⋙ (Functor.whiskeringRight C E E).obj
              (L ⋙ R)).rightDerivedMappedDiagram L n)) d) ∧
        (FunctorFamily.HasDimension (fun n => limit (Φ.rightDerivedMappedDiagram L n)) d ↔
          FunctorFamily.HasDimension (fun n =>
            limit ((Φ ⋙ (Functor.whiskeringRight C E E).obj
              (L ⋙ R)).rightDerivedMappedDiagram L n)) d) := by
  refine ⟨FunctorFamily.support_natIso
    (fun n => adj.rightDerivedLocalizedLimitUnitIso Φ n), ?_⟩
  intro d
  exact ⟨FunctorFamily.vanishesAbove_natIso_iff
      (fun n => adj.rightDerivedLocalizedLimitUnitIso Φ n) d,
    FunctorFamily.hasDimension_natIso_iff
      (fun n => adj.rightDerivedLocalizedLimitUnitIso Φ n) d⟩

end CategoryTheory.Adjunction
