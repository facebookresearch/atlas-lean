/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReedyGenerated
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenAdjunction
public import MathlibExt.AlgebraicTopology.SimplicialObject.CotensorRelativeMatching
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# The Quillen criterion for simplex cotensor resolutions

A parametrized tensor–cotensor adjunction turns a lifting problem against the boundary
cotensor map into a lifting problem against a tensor pushout-product. Since standard simplex
boundaries are cofibrations, the two pushout-product laws with a scalar cofibration give
preservation of fibrations and trivial fibrations by the simplex cotensor resolution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w wκ

open CategoryTheory Limits MorphismProperty Opposite
open scoped SSet.modelCategoryQuillen

namespace HomotopicalAlgebra.CotensorResolution

open SimplicialCotensorMatching

variable {C : Type u} [Category.{v} C]
  (U : SSet.{w}ᵒᵖ ⥤ C ⥤ C)

/-- The right functor sends an object to its cotensors by the standard simplices. -/
def right : C ⥤ SimplicialObject C :=
  U.flip ⋙ (Functor.whiskeringLeft SimplexCategoryᵒᵖ SSet.{w}ᵒᵖ C).obj SSet.stdSimplex.op

/-- The degree component is the original map of cotensors by the standard simplex. -/
theorem right_map {X Y : C} (p : X ⟶ Y) : (right U).map p = resolutionMap (U.flip.map p) := rfl

variable [ModelCategory C]
  {T : SSet.{w} ⥤ C ⥤ C} {U}
  (tc : T ⊣₂ U)
  {L : C → C ⥤ SSet.{w}ᵒᵖ} (scalar : ∀ X, L X ⊣ U.flip.obj X)

local notation "R" => SimplicialObject.reedyStructure
local notation "push" => Functor.PushoutObjObj.ofHasPushout

section RightClasses

variable
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → cofibrations C i → cofibrations C (push T k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : C⦄ (i : A ⟶ B),
    cofibrations SSet.{w} k → trivialCofibrations C i → trivialCofibrations C (push T k i).ι)

include tc scalar cof_triv in
/-- An original coefficient fibration induces a fibration of relative matching objects. -/
theorem matchingCorner_fibration {X Y : C} (p : X ⟶ Y) (hp : fibrations C p)
    (j : SimplexCategory) :
    fibrations C (ReedyStructure.matchingCorner R ((right U).map p) (op j)) := by
  apply (relativeMatchingCorner_mem_iff (U.flip.map p) (L X) (scalar X)
    (L Y) (scalar Y) j (fibrations C)).2
  let k := (SSet.boundary.{w} j.len).ι
  let sq := Functor.PullbackObjObj.ofHasPullback U k p
  have hk : cofibrations SSet.{w} k := monomorphisms.infer_property _
  change fibrations C sq.π
  rw [← trivialCofibrations_rlp C]
  intro A B i hi
  exact (tc.hasLiftingProperty_iff (push T k i) sq).mp
    (hasLiftingProperty_of_wfs _ _ (cof_triv k i hk hi) hp)

include tc scalar cof_cof in
/-- An original coefficient trivial fibration induces a trivial fibration of matching corners. -/
theorem matchingCorner_trivialFibration {X Y : C} (p : X ⟶ Y) (hp : trivialFibrations C p)
    (j : SimplexCategory) :
    trivialFibrations C (ReedyStructure.matchingCorner R ((right U).map p) (op j)) := by
  apply (relativeMatchingCorner_mem_iff (U.flip.map p) (L X) (scalar X)
    (L Y) (scalar Y) j (trivialFibrations C)).2
  let k := (SSet.boundary.{w} j.len).ι
  let sq := Functor.PullbackObjObj.ofHasPullback U k p
  have hk : cofibrations SSet.{w} k := monomorphisms.infer_property _
  change trivialFibrations C sq.π
  rw [← cofibrations_rlp C]
  intro A B i hi
  exact (tc.hasLiftingProperty_iff (push T k i) sq).mp
    (hasLiftingProperty_of_wfs _ _ (cof_cof k i hk hi) hp)

variable {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)

include tc scalar cof_triv in
/-- The simplex cotensor resolution sends a coefficient fibration to a Reedy fibration. -/
theorem right_map_fibration {X Y : C} (p : X ⟶ Y) (hp : fibrations C p) :
    letI := ReedyModel.generatedModelCategory R d
    fibrations (SimplicialObject C) ((right U).map p) := by
  intro j
  exact matchingCorner_fibration tc scalar cof_triv p hp j.unop

include tc scalar cof_cof in
/-- The simplex cotensor resolution sends a coefficient trivial fibration to a Reedy one. -/
theorem right_map_trivialFibration {X Y : C} (p : X ⟶ Y) (hp : trivialFibrations C p) :
    letI := ReedyModel.generatedModelCategory R d
    trivialFibrations (SimplicialObject C) ((right U).map p) := by
  let _ := ReedyModel.generatedModelCategory R d
  apply (ReedyModel.trivialFibration_iff_source R ((right U).map p)).2
  intro j
  exact matchingCorner_trivialFibration tc scalar cof_cof p hp j.unop

include tc scalar cof_cof cof_triv in
/-- The supplied realization adjunction with this exact right functor is Quillen. -/
theorem realization_isQuillen {realization : SimplicialObject C ⥤ C}
    (adj : realization ⊣ right U) :
    letI := ReedyModel.generatedModelCategory R d
    adj.IsQuillenAdjunction := by
  let _ := ReedyModel.generatedModelCategory R d
  exact Adjunction.IsQuillenAdjunction.mkOfPreservesFibrations (adj := adj)
    (fun _ _ p hp => right_map_fibration tc scalar cof_triv d p hp)
    (fun _ _ p hp => right_map_trivialFibration tc scalar cof_cof d p hp)

end RightClasses

end HomotopicalAlgebra.CotensorResolution
