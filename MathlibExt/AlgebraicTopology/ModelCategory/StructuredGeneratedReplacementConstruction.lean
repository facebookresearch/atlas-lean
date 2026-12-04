/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ConventionalReplacementConstruction
public import MathlibExt.AlgebraicTopology.ModelCategory.StructuredReplacementComparisons

/-!
# Structured replacements constructed from the actual generating sources

Independent original generating families and cardinals construct the base and
structured Q/R functors before the underlying comparisons are formed. The
forgetful functor creates the actual weak and fibrant classes. The resulting
comparison package retains all four complete small-object factor records and
the same free/forget adjunction, including its right derived universal property.
No replacement or desired underlying comparison is a constructor hypothesis.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe wC wD uC vC uD vD

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.StructuredGeneratedReplacementConstruction

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {κC : Cardinal.{wC}} [Fact κC.IsRegular] [OrderBot κC.ord.ToType]
  {κD : Cardinal.{wD}} [Fact κD.IsRegular] [OrderBot κD.ord.ToType]
  (U : D ⥤ C) (gC : CofibrantGenerationData C κC) (gD : CofibrantGenerationData D κD)
  (hW : weakEquivalences D = (weakEquivalences C).inverseImage U)
  {L : C ⥤ D} (adj : L ⊣ U)
  (hF : fibrations D = (fibrations C).inverseImage U)

local notation "dC" => GeneratedFunctorialReplacements.fromGeneration gC
local notation "dD" => GeneratedFunctorialReplacements.fromGeneration gD

/-- Actual generation and the created classes construct the complete structured comparison
package.
-/
def fromGeneration : StructuredReplacementComparisons.ComparisonData U :=
  StructuredReplacementComparisons.construct U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData
    gD.cofibrantFactorizationData gD.fibrantFactorizationData hW adj hF

local notation "data" => fromGeneration U gC gD hW adj hF

/-- The whole original base replacement record is constructed by its original generating sources. -/
theorem base : (data).base = dC := rfl

/-- The whole original structured replacement record is constructed by its original generating
sources.
-/
theorem structured : (data).structured = dD := rfl

/-- Every complete original factor survives in the constructed comparison package. -/
theorem original_factors :
    (data).base.cofibrantFactor = gC.cofibrantFactorizationData ∧
      (data).base.fibrantFactor = gC.fibrantFactorizationData ∧
      (data).structured.cofibrantFactor = gD.cofibrantFactorizationData ∧
      (data).structured.fibrantFactor = gD.fibrantFactorizationData := ⟨rfl, rfl, rfl, rfl⟩

/-- The complete original structured Q functor, including every object and morphism, is retained. -/
theorem Q : (data).structured.Q = (dD).Q := rfl

/-- The complete original structured R functor, including every object and morphism, is retained. -/
theorem R : (data).structured.R = (dD).R := rfl

/-- The first underlying Q comparison is the original forgotten generated counit. -/
def underlyingQCounit : (dD).Q ⋙ U ⟶ U :=
  StructuredReplacementComparisons.underlyingQCounit U
    gD.cofibrantFactorizationData gD.fibrantFactorizationData

/-- The second underlying Q comparison is the original generated base counit. -/
def baseQCounit : U ⋙ (dC).Q ⟶ U :=
  StructuredReplacementComparisons.baseQCounit U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData

omit [ModelCategory C] in
/-- Every underlying Q component uses the original structured counit and forgetful map. -/
theorem underlyingQCounit_app (X : D) :
    (underlyingQCounit U gD).app X = U.map ((dD).q.app X) :=
  StructuredReplacementComparisons.underlyingQCounit_app U
    gD.cofibrantFactorizationData gD.fibrantFactorizationData X

omit [ModelCategory D] in
/-- Every base Q component is the original base counit at the original underlying object. -/
theorem baseQCounit_app (X : D) :
    (baseQCounit U gC).app X = (dC).q.app (U.obj X) :=
  StructuredReplacementComparisons.baseQCounit_app U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData X

include hW in
/-- The complete forgotten Q leg is weak by the actual created weak class. -/
theorem underlyingQCounit_weak (X : D) :
    weakEquivalences C ((underlyingQCounit U gD).app X) :=
  StructuredReplacementComparisons.underlyingQCounit_weak U
    gD.cofibrantFactorizationData gD.fibrantFactorizationData hW X

omit [ModelCategory D] in
/-- The complete base Q leg is weak by the original generated counit. -/
theorem baseQCounit_weak (X : D) :
    weakEquivalences C ((baseQCounit U gC).app X) :=
  StructuredReplacementComparisons.baseQCounit_weak U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData X

/-- The first fibrant underlying comparison is the original base unit at the forgotten R object. -/
def fibrantLeft : (dD).R ⋙ U ⟶ ((dD).R ⋙ U) ⋙ (dC).R :=
  StructuredReplacementComparisons.fibrantZigzagLeft U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData
    gD.cofibrantFactorizationData gD.fibrantFactorizationData

/-- The other fibrant comparison applies the original base R to the forgotten structured unit. -/
def fibrantRight : U ⋙ (dC).R ⟶ ((dD).R ⋙ U) ⋙ (dC).R :=
  StructuredReplacementComparisons.fibrantZigzagRight U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData
    gD.cofibrantFactorizationData gD.fibrantFactorizationData

/-- The left fibrant comparison retains its actual original unit component. -/
theorem fibrantLeft_app (X : D) :
    (fibrantLeft U gC gD).app X = (dC).r.app (U.obj ((dD).R.obj X)) :=
  StructuredReplacementComparisons.fibrantZigzagLeft_app U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData
    gD.cofibrantFactorizationData gD.fibrantFactorizationData X

/-- The right fibrant comparison retains both actual original map functions. -/
theorem fibrantRight_app (X : D) :
    (fibrantRight U gC gD).app X = (dC).R.map (U.map ((dD).r.app X)) :=
  StructuredReplacementComparisons.fibrantZigzagRight_app U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData
    gD.cofibrantFactorizationData gD.fibrantFactorizationData X

/-- The full first fibrant comparison leg is weak in the original base model. -/
theorem fibrantLeft_weak (X : D) :
    weakEquivalences C ((fibrantLeft U gC gD).app X) :=
  StructuredReplacementComparisons.fibrantZigzagLeft_weak U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData
    gD.cofibrantFactorizationData gD.fibrantFactorizationData X

include hW in
/-- The full other fibrant leg is weak by created weakness and proved base R preservation. -/
theorem fibrantRight_weak (X : D) :
    weakEquivalences C ((fibrantRight U gC gD).app X) :=
  StructuredReplacementComparisons.fibrantZigzagRight_weak U
    gC.cofibrantFactorizationData gC.fibrantFactorizationData
    gD.cofibrantFactorizationData gD.fibrantFactorizationData hW X

/-- The complete derived right map uses the same generated structured R and forgetful map. -/
theorem chosen_map {X Y : D} (f : X ⟶ Y) :
    (data).chosen.map ((weakEquivalences D).Q.map f) =
      (weakEquivalences C).Q.map (U.map ((dD).R.map f)) :=
  StructuredReplacementComparisons.chosenRight_map U
    gD.cofibrantFactorizationData gD.fibrantFactorizationData hW adj hF f

/-- The constructed underlying Q isomorphism is natural on every original structured morphism. -/
theorem qComparison_naturality {X Y : D} (f : X ⟶ Y) :
    (((data).structured.Q ⋙ U) ⋙ (weakEquivalences C).Q).map f ≫ (data).qComparison.hom.app Y =
      (data).qComparison.hom.app X ≫ ((U ⋙ (data).base.Q) ⋙ (weakEquivalences C).Q).map f :=
  (data).qComparison.hom.naturality f

/-- The constructed underlying R isomorphism is natural on every original structured morphism. -/
theorem rComparison_naturality {X Y : D} (f : X ⟶ Y) :
    (((data).structured.R ⋙ U) ⋙ (weakEquivalences C).Q).map f ≫ (data).rComparison.hom.app Y =
      (data).rComparison.hom.app X ≫ ((U ⋙ (data).base.R) ⋙ (weakEquivalences C).Q).map f :=
  (data).rComparison.hom.naturality f

end HomotopicalAlgebra.StructuredGeneratedReplacementConstruction
