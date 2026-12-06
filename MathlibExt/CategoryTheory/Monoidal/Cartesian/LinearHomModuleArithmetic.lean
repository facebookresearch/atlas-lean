/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleEvaluation

/-!
# Pointwise arithmetic of linear evaluations

In a braided Cartesian category, the zero arrow and pointwise sums and negatives of arrows
`M.X ⊗ A ⟶ N.X` that are linear in their vector argument are again linear, over any internal ring.
For a commutative internal ring, multiplying a linear evaluation by a coefficient `c : A ⟶ R`, read
on the parameter factor, is again linear. Values are computed at arbitrary generalized vectors and
parameters.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C}

section Additive

variable [RingObj R] {A T : C} {M N : ModuleObjCat R}

/-- For internal `R`-modules in a braided Cartesian category, the zero arrow
`M.X ⊗ A ⟶ N.X` has value zero at every generalized vector and parameter. -/
lemma linearEvaluationValue_zero (x : T ⟶ M.X) (a : T ⟶ A) :
    linearEvaluationValue (0 : M.X ⊗ A ⟶ N.X) x a = 0 := AddMonObj.comp_zero _

/-- For internal `R`-modules in a braided Cartesian category, the value of a pointwise sum
`f + g : M.X ⊗ A ⟶ N.X` is the sum of the values of `f` and `g`. -/
lemma linearEvaluationValue_add (f g : M.X ⊗ A ⟶ N.X) (x : T ⟶ M.X) (a : T ⟶ A) :
    linearEvaluationValue (f + g) x a =
      linearEvaluationValue f x a + linearEvaluationValue g x a := AddMonObj.comp_add _ _ _

/-- For internal `R`-modules in a braided Cartesian category, the value of a pointwise negative
`-f : M.X ⊗ A ⟶ N.X` is the negative of the value of `f`. -/
lemma linearEvaluationValue_neg (f : M.X ⊗ A ⟶ N.X) (x : T ⟶ M.X) (a : T ⟶ A) :
    linearEvaluationValue (-f) x a = -linearEvaluationValue f x a := AddGrpObj.comp_neg _ _

/-- For internal `R`-modules in a braided Cartesian category and `c : A ⟶ R`, the value of
`(snd M.X A ≫ c) • f` at `x : T ⟶ M.X`, `a : T ⟶ A` is `(a ≫ c) •` the value of `f`. -/
lemma linearEvaluationValue_smul (c : A ⟶ R) (f : M.X ⊗ A ⟶ N.X)
    (x : T ⟶ M.X) (a : T ⟶ A) :
    linearEvaluationValue ((snd M.X A ≫ c) • f) x a =
      (a ≫ c) • linearEvaluationValue f x a := by
  simp only [linearEvaluationValue, ModObj.comp_smul, lift_snd_assoc]

/-- For internal `R`-modules in a braided Cartesian category, the zero arrow
`M.X ⊗ A ⟶ N.X` is linear in its vector argument. -/
lemma IsLinearEvaluation.zero (M N : ModuleObjCat R) (A : C) :
    IsLinearEvaluation M N (0 : M.X ⊗ A ⟶ N.X) where
  map_add x y a := by simp only [linearEvaluationValue_zero, add_zero]
  map_smul r x a := by simp only [linearEvaluationValue_zero, smul_zero]

/-- For internal `R`-modules in a braided Cartesian category, the pointwise sum of two arrows
`M.X ⊗ A ⟶ N.X` that are linear in their vector argument is linear. -/
lemma IsLinearEvaluation.add {f g : M.X ⊗ A ⟶ N.X}
    (hf : IsLinearEvaluation M N f) (hg : IsLinearEvaluation M N g) :
    IsLinearEvaluation M N (f + g) where
  map_add x y a := by
    simp only [linearEvaluationValue_add, hf.map_add, hg.map_add]
    exact add_add_add_comm _ _ _ _
  map_smul r x a := by
    simp only [linearEvaluationValue_add, hf.map_smul, hg.map_smul, smul_add]

/-- For internal `R`-modules in a braided Cartesian category, the pointwise negative of an arrow
`M.X ⊗ A ⟶ N.X` that is linear in its vector argument is linear. -/
lemma IsLinearEvaluation.neg {f : M.X ⊗ A ⟶ N.X} (hf : IsLinearEvaluation M N f) :
    IsLinearEvaluation M N (-f) where
  map_add x y a := by simp only [linearEvaluationValue_neg, hf.map_add, neg_add]
  map_smul r x a := by simp only [linearEvaluationValue_neg, hf.map_smul, smul_neg]

end Additive

section Scalar

variable [CommRingObj R] {A : C} {M N : ModuleObjCat R}

/-- For a commutative internal ring `R` in a braided Cartesian category and `c : A ⟶ R`, if
`f : M.X ⊗ A ⟶ N.X` is linear in its vector argument then so is `(snd M.X A ≫ c) • f`. -/
lemma IsLinearEvaluation.smul (c : A ⟶ R) {f : M.X ⊗ A ⟶ N.X}
    (hf : IsLinearEvaluation M N f) :
    IsLinearEvaluation M N ((snd M.X A ≫ c) • f) where
  map_add x y a := by
    simp only [linearEvaluationValue_smul, hf.map_add, smul_add]
  map_smul r x a := by
    simp only [linearEvaluationValue_smul, hf.map_smul, smul_smul]
    rw [mul_comm]

end Scalar

end CategoryTheory.ModuleObjCat
