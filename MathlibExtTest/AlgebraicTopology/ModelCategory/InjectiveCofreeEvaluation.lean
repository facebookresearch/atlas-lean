/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.FunctorInjective.CofreeEvaluation

/-!
# The exact SDK36 cofree comparison over public Main

Check the actual lifting transposition and both cofree right bounds on the original functor
category. Test the literal Hom-coordinate maps and adjunction unit and counit without a diagram
model assumption or a changed original index.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w uD vD uC vC

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open CategoryTheory.Presentable.Completeness
  (cofree evaluationCofreeAdjunction homProducts cofree_coefficient_map_π cofree_map_π)
open HomotopicalAlgebra.FunctorInjective

namespace InjectiveCofreeEvaluationTest

variable {D : Type uD} [Category.{vD} D] {C : Type uC} [Category.{vC} C]
  (κLP : Cardinal.{w}) [Fact κLP.IsRegular] [IsCardinalLocallyPresentable C κLP]
  {S : Type w} [SmallCategory S] (s : D ≌ S)

/-- The whole square for the literal native cofree map is tested on the original component. -/
theorem exact_lifting (i : D) {X Y : D ⥤ C} (f : X ⟶ Y) {A B : C} (p : A ⟶ B) :
    let _ (e g : D) : HasProductsOfShape (e ⟶ g) C := homProducts C κLP s e g
    HasLiftingProperty f ((evaluationRightAdjoint C i).map p) ↔
      HasLiftingProperty (((evaluation D C).obj i).map f) p :=
  evaluationCofree_hasLiftingProperty_iff κLP s i f p

example (i j k : D) (a : j ⟶ k) (b : k ⟶ i) (X : D ⥤ C) {A B : C} (f : A ⟶ B) :
    let _ (e g : D) : HasProductsOfShape (e ⟶ g) C := homProducts C κLP s e g
    let _ (e : D) (T : C) : HasLimit (Discrete.functor (fun _ : e ⟶ i => T)) :=
      (homProducts C κLP s e i).has_limit _
    (((evaluationRightAdjoint C i).map f).app k ≫ Pi.π (fun _ : k ⟶ i => B) b =
      Pi.π (fun _ : k ⟶ i => A) b ≫ f) ∧
    (((evaluationRightAdjoint C i).obj A).map a ≫ Pi.π (fun _ : k ⟶ i => A) b =
      Pi.π (fun _ : j ⟶ i => A) (a ≫ b)) ∧
    (((evaluationAdjunctionLeft C i).unit.app X).app k ≫ Pi.π (fun _ : k ⟶ i => X.obj i) b =
      X.map b) ∧
    ((evaluationAdjunctionLeft C i).counit.app A = Pi.π (fun _ : i ⟶ i => A) (𝟙 i)) :=
  ⟨cofree_coefficient_map_π C κLP s i k f b, cofree_map_π C κLP s i a A b,
    evaluationCofree_unit_π κLP s i k X b, evaluationCofree_counit κLP s i A⟩

example [ModelCategory C] (i : D) {A B : C} (p : A ⟶ B) :
    let _ (e g : D) : HasProductsOfShape (e ⟶ g) C := homProducts C κLP s e g
    (fibrations C p →
      ((trivialCofibrations C).functorCategory D).rlp ((evaluationRightAdjoint C i).map p)) ∧
    (trivialFibrations C p →
      ((cofibrations C).functorCategory D).rlp ((evaluationRightAdjoint C i).map p)) :=
  ⟨evaluationCofree_map_mem_objectwiseTrivialCofibrations_rlp κLP s i p,
    evaluationCofree_map_mem_objectwiseCofibrations_rlp κLP s i p⟩

end InjectiveCofreeEvaluationTest
