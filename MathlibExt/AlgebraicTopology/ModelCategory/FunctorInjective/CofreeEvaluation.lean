/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Presentable.Completeness
public import MathlibExt.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Cofree evaluation and the original pointwise left classes

The cofree values and complete adjunction are the existing native choices determined by the
original Hom-products. Transposing a lifting square tests exactly the original evaluated map.
This computes the two right-class bounds for the cofree functor without assuming an injective
model dictionary or identifying any bounded generator family with all objectwise cofibrations.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w uD vD uC vC

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Presentable.Completeness (cofree evaluationCofreeAdjunction homProducts)

namespace HomotopicalAlgebra.FunctorInjective

variable {D : Type uD} [Category.{vD} D] {C : Type uC} [Category.{vC} C]
  (κLP : Cardinal.{w}) [Fact κLP.IsRegular] [IsCardinalLocallyPresentable C κLP]
  {S : Type w} [SmallCategory S] (s : D ≌ S)

local notation "CF" => cofree C κLP s
local notation "EA" => evaluationCofreeAdjunction C κLP s

/-- In the actual cofree unit, each projection is the original diagram structure map. -/
theorem evaluationCofree_unit_π (i j : D) (X : D ⥤ C) (a : j ⟶ i) :
    let _ : HasLimit (Discrete.functor (fun _ : j ⟶ i => X.obj i)) :=
      (homProducts C κLP s j i).has_limit _
    ((EA i).unit.app X).app j ≫ Pi.π (fun _ : j ⟶ i => X.obj i) a = X.map a := by
  let _ (e f : D) : HasProductsOfShape (e ⟶ f) C := homProducts C κLP s e f
  let _ : HasLimit (Discrete.functor (fun _ : j ⟶ i => X.obj i)) :=
    (homProducts C κLP s j i).has_limit _
  change ((evaluationAdjunctionLeft C i).unit.app X).app j ≫
    Pi.π (fun _ : j ⟶ i => X.obj i) a = _
  simp [evaluationAdjunctionLeft_unit_app_app]

/-- The cofree counit is projection at the identity of the original index. -/
theorem evaluationCofree_counit (i : D) (X : C) :
    let _ : HasLimit (Discrete.functor (fun _ : i ⟶ i => X)) :=
      (homProducts C κLP s i i).has_limit _
    (EA i).counit.app X = Pi.π (fun _ : i ⟶ i => X) (𝟙 i) := by
  let _ (e f : D) : HasProductsOfShape (e ⟶ f) C := homProducts C κLP s e f
  let _ : HasLimit (Discrete.functor (fun _ : i ⟶ i => X)) :=
    (homProducts C κLP s i i).has_limit _
  change (evaluationAdjunctionLeft C i).counit.app X = _
  simp [evaluationAdjunctionLeft_counit_app]

/-- Literal evaluation and the native cofree map transpose the entire lifting property. -/
theorem evaluationCofree_hasLiftingProperty_iff (i : D) {X Y : D ⥤ C} (f : X ⟶ Y)
    {A B : C} (p : A ⟶ B) :
    HasLiftingProperty f ((CF i).map p) ↔ HasLiftingProperty (f.app i) p :=
  ((EA i).hasLiftingProperty_iff f p).symm

variable [ModelCategory C]

/-- The actual cofree of a coefficient fibration lifts against all pointwise trivial cofs. -/
theorem evaluationCofree_map_mem_objectwiseTrivialCofibrations_rlp (i : D) {A B : C}
    (p : A ⟶ B) (hp : fibrations C p) :
    ((trivialCofibrations C).functorCategory D).rlp ((CF i).map p) := by
  intro X Y f hf
  apply (evaluationCofree_hasLiftingProperty_iff κLP s i f p).mpr
  have hc := hf i
  rw [← fibrations_llp C] at hc
  exact hc p hp

/-- The actual cofree of a coefficient trivial fibration lifts against all pointwise cofs. -/
theorem evaluationCofree_map_mem_objectwiseCofibrations_rlp (i : D) {A B : C}
    (p : A ⟶ B) (hp : trivialFibrations C p) :
    ((cofibrations C).functorCategory D).rlp ((CF i).map p) := by
  intro X Y f hf
  apply (evaluationCofree_hasLiftingProperty_iff κLP s i f p).mpr
  have hc := hf i
  rw [← trivialFibrations_llp C] at hc
  exact hc p hp

end HomotopicalAlgebra.FunctorInjective
