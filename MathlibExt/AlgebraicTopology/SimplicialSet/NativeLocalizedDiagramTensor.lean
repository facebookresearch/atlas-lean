/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationLeftUnit
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided

/-!
# Localizing the native pointwise tensor of bisimplicial sets

The given scalar pushout-product laws and the identification of coefficient cofibrations
with monomorphisms imply stability of pointwise weak equivalences under the native tensor.
Use Mathlib's monoidal localization with the literal constant zero simplex as chosen unit.
The comparison maps on original objects keep the point-set associator, braiding and
unitors. We also record the compatibility of the chosen replacements with those tensor
charts, and the original counit square for the separately constructed realization comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uD vD uH vH

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators
  (realization scalar unitDiagram zeroSimplexUnitIso leftUnitMap rightUnitMap comparison_natural)

namespace SSet.DerivedNativeRealizationTensor

variable [ModelCategory SSet.{w}]

section Stability

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

include tc cof_cof cof_triv hcof in
/-- The tensor of two pointwise weak equivalences is pointwise weak, without replacing the maps. -/
theorem diagram_tensor_mem_weak {X X' Y Y' : SimplicialObject SSet.{w}} (f : X ⟶ X')
    (g : Y ⟶ Y') (hf : diagramWeak f) (hg : diagramWeak g) : diagramWeak (f ⊗ₘ g) := by
  intro j
  exact tensor_mem_weakEquivalences tc cof_cof cof_triv hcof (f.app j) (g.app j) (hf j) (hg j)
    (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)
    (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)

include tc cof_cof cof_triv hcof in
/-- The pointwise weak class of the native diagram tensor admits monoidal localization. -/
theorem diagramWeak_isMonoidal : (diagramWeak.{w}).IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' _ (diagram_tensor_mem_weak tc cof_cof cof_triv hcof)

end Stability

/-- Identify the ordinary pointwise tensor unit with the original constant zero simplex. -/
def diagramUnitIso : (𝟙_ (SimplicialObject SSet.{w})) ≅ unitDiagram.{w} :=
  ((SimplicialObject.const _).mapIso zeroSimplexUnitIso.{w}).symm

section Localized

variable [hW : (diagramWeak.{w}).IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{w} ⥤ D)
  [dl.IsLocalization diagramWeak]

/-- The localized native diagram tensor, with the image of the original constant zero simplex
as its unit. The `IsMonoidal` hypothesis is supplied by `diagramWeak_isMonoidal`. -/
abbrev LocalizedDiagramTensor := LocalizedMonoidal dl diagramWeak (dl.mapIso diagramUnitIso)

/-- The original diagram localization functor with its localized tensor structure. -/
abbrev tensorLocalization : SimplicialObject SSet.{w} ⥤ LocalizedDiagramTensor dl :=
  Localization.Monoidal.toMonoidalCategory dl diagramWeak (dl.mapIso diagramUnitIso)

local notation "L" => tensorLocalization dl

/-- The tensor factorization on a pair of original objects. -/
abbrev diagramTensorChart (X Y : SimplicialObject SSet.{w}) :
    (L).obj X ⊗ (L).obj Y ≅ (L).obj (X ⊗ Y) :=
  Localization.Monoidal.μ dl diagramWeak (dl.mapIso diagramUnitIso) X Y

local notation "μ" => diagramTensorChart dl

/-- The localized associator on original objects is the original associator in tensor charts. -/
theorem localized_diagram_associator (X Y Z : SimplicialObject SSet.{w}) :
    (α_ ((L).obj X) ((L).obj Y) ((L).obj Z)).hom =
      ((μ X Y).hom ⊗ₘ 𝟙 _) ≫ (μ (X ⊗ Y) Z).hom ≫ (L).map (α_ X Y Z).hom ≫
        (μ X (Y ⊗ Z)).inv ≫ (𝟙 _ ⊗ₘ (μ Y Z).inv) :=
  Localization.Monoidal.associator_hom_app dl diagramWeak (dl.mapIso diagramUnitIso) X Y Z

/-- The localized braiding uses the original point-set braiding between the tensor charts. -/
theorem localized_diagram_braiding (X Y : SimplicialObject SSet.{w}) :
    (β_ ((L).obj X) ((L).obj Y)).hom =
      (μ X Y).hom ≫ (L).map (β_ X Y).hom ≫ (μ Y X).inv :=
  Localization.Monoidal.β_hom_app dl diagramWeak (dl.mapIso diagramUnitIso) X Y

/-- The localized left unitor uses the actual constant-zero-simplex diagram unitor. -/
theorem localized_diagram_leftUnitor (X : SimplicialObject SSet.{w}) :
    (λ_ ((L).obj X)).hom = (μ unitDiagram X).hom ≫ (L).map (leftUnitMap X) := by
  rw [Localization.Monoidal.leftUnitor_hom_app dl diagramWeak (dl.mapIso diagramUnitIso) X]
  change ((L).map diagramUnitIso.inv ▷ (L).obj X) ≫ (μ (𝟙_ _) X).hom ≫
      (L).map (λ_ X).hom = _
  rw [Localization.Monoidal.μ_natural_left_assoc, ← Functor.map_comp]
  rfl

/-- The localized right unitor uses the actual constant-zero-simplex diagram unitor. -/
theorem localized_diagram_rightUnitor (X : SimplicialObject SSet.{w}) :
    (ρ_ ((L).obj X)).hom = (μ X unitDiagram).hom ≫ (L).map (rightUnitMap X) := by
  rw [Localization.Monoidal.rightUnitor_hom_app dl diagramWeak (dl.mapIso diagramUnitIso) X]
  change ((L).obj X ◁ (L).map diagramUnitIso.inv) ≫ (μ X (𝟙_ _)).hom ≫
      (L).map (ρ_ X).hom = _
  rw [Localization.Monoidal.μ_natural_right_assoc, ← Functor.map_comp]
  rfl

variable {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)

/-- The actual Reedy counit gives an isomorphism in the diagram localization. -/
def diagramCounitIso (X : SimplicialObject SSet.{w}) : (L).obj ((Q).obj X) ≅ (L).obj X :=
  Localization.isoOfHom (L) diagramWeak ((q).app X) (counit_diagramWeak d X)

/-- The product of the two chosen counits has its exact point-set tensor as chart map. -/
theorem tensorCounit_chart (X Y : SimplicialObject SSet.{w}) :
    ((diagramCounitIso dl d X).hom ⊗ₘ (diagramCounitIso dl d Y).hom) ≫ (μ X Y).hom =
      (μ ((Q).obj X) ((Q).obj Y)).hom ≫ (L).map ((q).app X ⊗ₘ (q).app Y) := by
  have h := Functor.Monoidal.map_tensor (L) ((q).app X) ((q).app Y)
  change (L).map ((q).app X ⊗ₘ (q).app Y) =
    (μ ((Q).obj X) ((Q).obj Y)).inv ≫
      ((diagramCounitIso dl d X).hom ⊗ₘ (diagramCounitIso dl d Y).hom) ≫ (μ X Y).hom at h
  rw [h, Iso.hom_inv_id_assoc]

end Localized

section Realization

variable {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "c" => SSet.RealizationDiagonalGenerators.comparison

/-- The chosen binary realization comparison is compatible with the tensor of the two original
counits. The source also retains the extra counit of the tensor replacement. -/
theorem chosenComparison_counit_square (X Y : SimplicialObject SSet.{w}) :
    comparison d X Y ≫ (realization.map ((q).app X) ⊗ₘ realization.map ((q).app Y)) =
      realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫ ((q).app X ⊗ₘ (q).app Y)) ≫ c X Y := by
  rw [comparison, realization.map_comp, Category.assoc, ← comparison_natural, Category.assoc]
  rfl

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{w} ⥤ D)
  [dl.IsLocalization diagramWeak]
  {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
  [loc.IsLocalization (weakEquivalences SSet.{w})]

/-- The same counit square for the specific descended comparison in its original charts. -/
theorem descendedComparison_counit_square (X Y : SimplicialObject SSet.{w}) :
    onOriginal d tc sk cof_cof cof_triv hcof loc dl X Y ≫
      loc.map (realization.map ((q).app X) ⊗ₘ realization.map ((q).app Y)) =
    loc.map (realization.map ((q).app ((Q).obj X ⊗ (Q).obj Y) ≫ ((q).app X ⊗ₘ (q).app Y))) ≫
      loc.map (c X Y) := by
  rw [onOriginal_eq]
  simpa only [Functor.map_comp] using congrArg (fun k => loc.map k)
    (chosenComparison_counit_square d X Y)

end Realization
end SSet.DerivedNativeRealizationTensor
