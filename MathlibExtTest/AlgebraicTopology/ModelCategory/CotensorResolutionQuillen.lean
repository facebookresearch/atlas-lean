/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CotensorResolutionQuillen

/-!
# Cotensor resolution and the generated Reedy right classes

Check the original maps, both right classes and the supplied realization adjunction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w wκ

open CategoryTheory Limits Opposite HomotopicalAlgebra CotensorResolution
open scoped SSet.modelCategoryQuillen

namespace CotensorResolutionQuillenTest

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {T : SSet.{w} ⥤ C ⥤ C} (U : SSet.{w}ᵒᵖ ⥤ C ⥤ C) (tc : T ⊣₂ U)
  {L : C → C ⥤ SSet.{w}ᵒᵖ} (scalar : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → cofibrations C i →
      cofibrations C (Functor.PushoutObjObj.ofHasPushout T k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → trivialCofibrations C i →
      trivialCofibrations C (Functor.PushoutObjObj.ofHasPushout T k i).ι)
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType] (d : CofibrantGenerationData C κ)

omit [ModelCategory C] in
/-- The right-adjoint map at each simplex really is the original scalar-cotensor map. -/
theorem right_map_app {X Y : C} (p : X ⟶ Y) (j : SimplexCategoryᵒᵖ) :
    ((right U).map p).app j = (U.obj (op (SSet.stdSimplex.obj j.unop))).map p := rfl

example {X Y : C} (p : X ⟶ Y) (hp : fibrations C p) :
    letI := ReedyModel.generatedModelCategory SimplicialObject.reedyStructure d
    fibrations (SimplicialObject C) ((right U).map p) :=
  right_map_fibration tc scalar cof_triv d p hp

example {X Y : C} (p : X ⟶ Y) (hp : trivialFibrations C p) :
    letI := ReedyModel.generatedModelCategory SimplicialObject.reedyStructure d
    trivialFibrations (SimplicialObject C) ((right U).map p) :=
  right_map_trivialFibration tc scalar cof_cof d p hp

example {realization : SimplicialObject C ⥤ C} (adj : realization ⊣ right U) :
    letI := ReedyModel.generatedModelCategory SimplicialObject.reedyStructure d
    adj.IsQuillenAdjunction :=
  realization_isQuillen tc scalar cof_cof cof_triv d adj

end CotensorResolutionQuillenTest
