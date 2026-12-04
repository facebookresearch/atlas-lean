/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedAdjunctionCoherence

/-! The compositor mate uses the original middle Q counit and R unit, even when they
come from two independently supplied small-object constructions. -/

public section

set_option autoImplicit false

universe uC uD uE vC vD vE wC wDQ wDR wE

open CategoryTheory Functor MorphismProperty HomotopicalAlgebra
open HomotopicalAlgebra.DerivedFunctorCoherence
open HomotopicalAlgebra.DerivedAdjunctionCoherence

namespace DerivedAdjunctionSeparateChoiceClients

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {E : Type uE} [Category.{vE} E] [ModelCategory E]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
  {M : D ⥤ E} {S : E ⥤ D} (adj₂ : M ⊣ S) [adj₂.IsQuillenAdjunction]
  {κC : Cardinal.{wC}} [Fact κC.IsRegular] [OrderBot κC.ord.ToType]
  {κDQ : Cardinal.{wDQ}} [Fact κDQ.IsRegular] [OrderBot κDQ.ord.ToType]
  {κDR : Cardinal.{wDR}} [Fact κDR.IsRegular] [OrderBot κDR.ord.ToType]
  {κE : Cardinal.{wE}} [Fact κE.IsRegular] [OrderBot κE.ord.ToType]
  (dC : CofibrantGenerationData C κC) (dDQ : CofibrantGenerationData D κDQ)
  (dDR : CofibrantGenerationData D κDR) (dE : CofibrantGenerationData E κE)

local notation "qC₀" => GeneratedFunctorialReplacements.fromGeneration dC
local notation "qD₀" => GeneratedFunctorialReplacements.fromGeneration dDQ
local notation "rD₀" => GeneratedFunctorialReplacements.fromGeneration dDR
local notation "rE₀" => GeneratedFunctorialReplacements.fromGeneration dE

/-- The two middle replacements retain the separate factor records that produced them. -/
theorem originalMiddleFactors : (qD₀).cofibrantFactor = dDQ.cofibrantFactorizationData ∧
    (rD₀).fibrantFactor = dDR.fibrantFactorizationData := ⟨rfl, rfl⟩

example (X : C) :
    (leftCompositionIso adj adj₂ qC₀ qD₀).hom.app ((projection C).obj X) =
      (projection E).map (M.map ((GeneratedFunctorialReplacements.counit dDQ).app
        (L.obj ((GeneratedFunctorialReplacements.Q dC).obj X)))) :=
  leftCompositionIso_app adj adj₂ qC₀ qD₀ X

example (Y : E) :
    (rightCompositionIso adj adj₂ rD₀ rE₀).hom.app ((projection E).obj Y) =
      (projection C).map (R.map ((GeneratedFunctorialReplacements.unit dDR).app
        (S.obj ((GeneratedFunctorialReplacements.R dE).obj Y)))) :=
  rightCompositionIso_app adj adj₂ rD₀ rE₀ Y

example (X : (weakEquivalences C).Localization) (Y : (weakEquivalences E).Localization)
    (f : (left (adj.comp adj₂) qC₀).obj X ⟶ Y) :
    (((chosenAdjunction adj qC₀ rD₀).comp (chosenAdjunction adj₂ qD₀ rE₀)).homEquiv X Y)
        ((leftCompositionIso adj adj₂ qC₀ qD₀).hom.app X ≫ f) =
      homEquiv (adj.comp adj₂) qC₀ rE₀ X Y f ≫
        (rightCompositionIso adj adj₂ rD₀ rE₀).hom.app Y :=
  composition_hom_mate_of_separate_choices adj qC₀ rD₀ adj₂ qD₀ rE₀ X Y f

example (X : (weakEquivalences C).Localization) (Y : (weakEquivalences E).Localization)
    (g : X ⟶ (right (adj.comp adj₂) rE₀).obj Y) :
    ((((chosenAdjunction adj qC₀ rD₀).comp (chosenAdjunction adj₂ qD₀ rE₀)).homEquiv X Y).symm)
        (g ≫ (rightCompositionIso adj adj₂ rD₀ rE₀).hom.app Y) =
      (leftCompositionIso adj adj₂ qC₀ qD₀).hom.app X ≫
        (homEquiv (adj.comp adj₂) qC₀ rE₀ X Y).symm g := by
  apply (((chosenAdjunction adj qC₀ rD₀).comp (chosenAdjunction adj₂ qD₀ rE₀)).homEquiv
    X Y).injective
  rw [Equiv.apply_symm_apply, composition_hom_mate_of_separate_choices, Equiv.apply_symm_apply]

end DerivedAdjunctionSeparateChoiceClients
