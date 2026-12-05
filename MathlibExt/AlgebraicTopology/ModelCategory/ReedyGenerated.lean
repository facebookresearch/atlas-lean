/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.Reedy
public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGeneratedFactorization

/-!
# Original generated coefficient factory clients of the Reedy model

The original category, degree, boundary maps and coefficient factories are retained.
Only the actual latching and matching shape (co)limits used by these constructions
are required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w uJ vJ uD uC vC uB vB uS vS uK vK

section ReedyPart1

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.ReedyModel

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [LinearOrder D] [WellFoundedLT D] (r : CategoryTheory.ReedyStructure J D)
  {C : Type uC} [Category.{vC} C] [ModelCategory C]
  [∀ j, HasLimitsOfShape (r.Matching j) C] [∀ j, HasColimitsOfShape (r.Latching j) C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType] (d : CofibrantGenerationData C κ)

/-- The Reedy model structure on the diagrams for the chosen generation data.
The model structure itself is independent of the choice of that data. -/
@[instance_reducible]
def generatedModelCategory : ModelCategory (J ⥤ C) :=
  let _ := d
  modelCategory (C := C) r

/-- The full generated Reedy cofibration factor retains the original
selected coefficient factory. -/
def generatedCofibrantFactorizationData :
    letI := generatedModelCategory r d
    FunctorialFactorizationData (cofibrations (J ⥤ C)) (trivialFibrations (J ⥤ C)) :=
  cofibrantFactorizationData r d.cofibrantFactorizationData

/-- The full generated Reedy fibration factor retains the original
selected coefficient factory. -/
def generatedFibrantFactorizationData :
    letI := generatedModelCategory r d
    FunctorialFactorizationData (trivialCofibrations (J ⥤ C)) (fibrations (J ⥤ C)) :=
  fibrantFactorizationData r d.fibrantFactorizationData

end HomotopicalAlgebra.ReedyModel

end ReedyPart1
