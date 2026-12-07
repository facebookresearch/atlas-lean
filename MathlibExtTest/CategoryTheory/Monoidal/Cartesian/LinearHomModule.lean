/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModule

/-!
Consumers for the pointwise linear-Hom module. The additive section uses arbitrary internal rings.
The scalar section uses commutative scalars and keeps the native carrier and evaluation map.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace LinearHomModuleTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Additive

variable {R : C} [RingObj R] (M N : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M N) (ModuleObjCat.lawRhs M N)]

example {T : C} (f g : T ⟶ ModuleObjCat.linearHom M N) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x
        (lift f (g ≫ ModuleObjCat.linearHomNeg M N) ≫ ModuleObjCat.linearHomAdd M N) =
      ModuleObjCat.evaluationPoints M N x f - ModuleObjCat.evaluationPoints M N x g := by
  rw [ModuleObjCat.linearHomAdd_pair_value, ModuleObjCat.linearHomNeg_value, sub_eq_add_neg]

example {T : C} (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x (toUnit T ≫ ModuleObjCat.linearHomZero M N) = 0 :=
  ModuleObjCat.linearHomZero_value M N (toUnit T) x

example {T : C} (q : T ⟶ ModuleObjCat.linearHom M N ⊗ ModuleObjCat.linearHom M N)
    (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x (q ≫ ModuleObjCat.linearHomAdd M N) =
      ModuleObjCat.evaluationPoints M N x (q ≫ fst _ _) +
        ModuleObjCat.evaluationPoints M N x (q ≫ snd _ _) :=
  ModuleObjCat.linearHomAdd_value M N q x

example : ModuleObjCat.linearHomEvaluation M N (ModuleObjCat.linearHomZero M N) = 0 :=
  ModuleObjCat.linearHomEvaluation_linearHomZero M N

example : ModuleObjCat.linearHomEvaluation M N (ModuleObjCat.linearHomAdd M N) =
    ModuleObjCat.linearHomEvaluation M N (fst _ _) +
      ModuleObjCat.linearHomEvaluation M N (snd _ _) :=
  ModuleObjCat.linearHomEvaluation_linearHomAdd M N

example : ModuleObjCat.linearHomEvaluation M N (ModuleObjCat.linearHomNeg M N) =
    -ModuleObjCat.linearHomEvaluation M N (𝟙 _) :=
  ModuleObjCat.linearHomEvaluation_linearHomNeg M N

example : (ModuleObjCat.linearHomAddGrpObj M N).add = ModuleObjCat.linearHomAdd M N := rfl

example : (ModuleObjCat.linearHomAddGrpObj M N).neg = ModuleObjCat.linearHomNeg M N := rfl

example :
    letI := ModuleObjCat.linearHomAddGrpObj M N
    IsCommAddMonObj (ModuleObjCat.linearHom M N) :=
  ModuleObjCat.isCommAddMonObj_linearHom M N

example : ModuleObjCat.linearHomZero M N ▷ ModuleObjCat.linearHom M N ≫
    ModuleObjCat.linearHomAdd M N = (λ_ _).hom := ModuleObjCat.linearHomZero_add M N

example : ModuleObjCat.linearHom M N ◁ ModuleObjCat.linearHomZero M N ≫
    ModuleObjCat.linearHomAdd M N = (ρ_ _).hom := ModuleObjCat.linearHomAdd_zero M N

example : ModuleObjCat.linearHomAdd M N ▷ ModuleObjCat.linearHom M N ≫
      ModuleObjCat.linearHomAdd M N =
    (α_ _ _ _).hom ≫ (ModuleObjCat.linearHom M N ◁ ModuleObjCat.linearHomAdd M N) ≫
      ModuleObjCat.linearHomAdd M N := ModuleObjCat.linearHomAdd_assoc M N

example : lift (ModuleObjCat.linearHomNeg M N) (𝟙 _) ≫ ModuleObjCat.linearHomAdd M N =
    toUnit _ ≫ ModuleObjCat.linearHomZero M N := ModuleObjCat.linearHomNeg_add M N

example : lift (𝟙 _) (ModuleObjCat.linearHomNeg M N) ≫ ModuleObjCat.linearHomAdd M N =
    toUnit _ ≫ ModuleObjCat.linearHomZero M N := ModuleObjCat.linearHomAdd_neg M N

end Additive

section Scalar

variable {R : C} [CommRingObj R] (M N : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M N) (ModuleObjCat.lawRhs M N)]

example : (ModuleObjCat.linearHomModule M N).X = ModuleObjCat.linearHom M N :=
  ModuleObjCat.linearHomModule_X M N

example : (ModuleObjCat.linearHomModule M N).moduleObj.toModObj.smul =
    ModuleObjCat.linearHomSMul M N := rfl

example {T : C} (c : T ⟶ R) (f : T ⟶ ModuleObjCat.linearHom M N) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x (lift c f ≫ ModuleObjCat.linearHomSMul M N) =
      c • ModuleObjCat.evaluationPoints M N x f :=
  ModuleObjCat.linearHomSMul_pair_value M N c f x

example {T : C} (q : T ⟶ R ⊗ ModuleObjCat.linearHom M N) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x (q ≫ ModuleObjCat.linearHomSMul M N) =
      (q ≫ fst _ _) • ModuleObjCat.evaluationPoints M N x (q ≫ snd _ _) :=
  ModuleObjCat.linearHomSMul_value M N q x

example : (ModuleObjCat.linearHomModObj M N).smul = ModuleObjCat.linearHomSMul M N := rfl

example : ModuleObjCat.linearHomEvaluation M N (ModuleObjCat.linearHomSMul M N) =
    (snd M.X (R ⊗ ModuleObjCat.linearHom M N) ≫ fst _ _) •
      ModuleObjCat.linearHomEvaluation M N (snd _ _) :=
  ModuleObjCat.linearHomEvaluation_linearHomSMul M N

example {T : C} (φ ψ : T ⟶ (ModuleObjCat.linearHomModule M N).X) (c : T ⟶ R) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x (c • (φ - ψ)) =
      c • ModuleObjCat.evaluationPoints M N x φ - c • ModuleObjCat.evaluationPoints M N x ψ := by
  rw [ModuleObjCat.evaluationPoints_linearHomModule_smul, sub_eq_add_neg,
    ModuleObjCat.evaluationPoints_linearHomModule_add,
    ModuleObjCat.evaluationPoints_linearHomModule_neg, smul_add, smul_neg, sub_eq_add_neg]

example {T : C} (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x (0 : T ⟶ (ModuleObjCat.linearHomModule M N).X) = 0 :=
  ModuleObjCat.evaluationPoints_linearHomModule_zero M N x

example : (ModuleObjCat.linearHomModule M N).moduleObj.toAddGrpObj.zero =
    ModuleObjCat.linearHomZero M N := ModuleObjCat.linearHomModule_zero M N

example : (ModuleObjCat.linearHomModule M N).moduleObj.toAddGrpObj.add =
    ModuleObjCat.linearHomAdd M N := ModuleObjCat.linearHomModule_add M N

example : (ModuleObjCat.linearHomModule M N).moduleObj.toAddGrpObj.neg =
    ModuleObjCat.linearHomNeg M N := ModuleObjCat.linearHomModule_neg M N

example : (ModuleObjCat.linearHomModule M N).moduleObj.toModObj.smul =
    ModuleObjCat.linearHomSMul M N := ModuleObjCat.linearHomModule_smul M N

example : η[R] ▷ ModuleObjCat.linearHom M N ≫ ModuleObjCat.linearHomSMul M N =
    (λ_ _).hom := ModuleObjCat.linearHom_one_smul M N

example : μ[R] ▷ ModuleObjCat.linearHom M N ≫ ModuleObjCat.linearHomSMul M N =
    (α_ R R _).hom ≫ (R ◁ ModuleObjCat.linearHomSMul M N) ≫
      ModuleObjCat.linearHomSMul M N := ModuleObjCat.linearHom_mul_smul M N

example {T : C} (c : T ⟶ R) (f g : T ⟶ ModuleObjCat.linearHom M N) :
    lift c (lift f g ≫ ModuleObjCat.linearHomAdd M N) ≫ ModuleObjCat.linearHomSMul M N =
      lift (lift c f ≫ ModuleObjCat.linearHomSMul M N)
        (lift c g ≫ ModuleObjCat.linearHomSMul M N) ≫ ModuleObjCat.linearHomAdd M N :=
  ModuleObjCat.linearHomSMul_add M N c f g

example {T : C} (c d : T ⟶ R) (f : T ⟶ ModuleObjCat.linearHom M N) :
    lift (lift c d ≫ σ[R]) f ≫ ModuleObjCat.linearHomSMul M N =
      lift (lift c f ≫ ModuleObjCat.linearHomSMul M N)
        (lift d f ≫ ModuleObjCat.linearHomSMul M N) ≫ ModuleObjCat.linearHomAdd M N :=
  ModuleObjCat.linearHom_add_smul M N c d f

end Scalar

end LinearHomModuleTest
