/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleComposition

/-!
Consumers for internal composition of complete linear families. The additive section uses an
arbitrary internal ring and the scalar section commutative scalars, both in a Cartesian closed
category with equalizers. The last section assumes only the closed source objects and the three
equalizers that the unit laws involve.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace LinearHomModuleCompositionTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Ring

variable [MonoidalClosed C] [HasEqualizers C] {R : C} [RingObj R] {M N P Q : ModuleObjCat R}

example {A T : C} (f : A ⟶ ModuleObjCat.linearHom M N) (g : A ⟶ ModuleObjCat.linearHom N P)
    (x : T ⟶ M.X) (a : T ⟶ A) :
    ModuleObjCat.linearEvaluationValue (ModuleObjCat.composeLinearEvaluation f g) x a =
      ModuleObjCat.evaluationPoints N P (ModuleObjCat.evaluationPoints M N x (a ≫ f)) (a ≫ g) :=
  ModuleObjCat.composeLinearEvaluation_value f g x a

example {A : C} (f : A ⟶ ModuleObjCat.linearHom M N) (g : A ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.IsLinearEvaluation M P (ModuleObjCat.composeLinearEvaluation f g) :=
  ModuleObjCat.composeLinearEvaluation_linear f g

example {T : C} (q : T ⟶ ModuleObjCat.linearHom M N ⊗ ModuleObjCat.linearHom N P)
    (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M P x (q ≫ ModuleObjCat.linearHomComposition M N P) =
      ModuleObjCat.evaluationPoints N P
        (ModuleObjCat.evaluationPoints M N x (q ≫ fst _ _)) (q ≫ snd _ _) :=
  ModuleObjCat.linearHomComposition_value M N P q x

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) (g : T ⟶ ModuleObjCat.linearHom N P)
    (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M P x (ModuleObjCat.composeLinearFamily f g) =
      ModuleObjCat.evaluationPoints N P (ModuleObjCat.evaluationPoints M N x f) g :=
  ModuleObjCat.composeLinearFamily_value f g x

example {A T : C} (q : T ⟶ A) (f : A ⟶ ModuleObjCat.linearHom M N)
    (g : A ⟶ ModuleObjCat.linearHom N P) :
    q ≫ ModuleObjCat.composeLinearFamily f g = ModuleObjCat.composeLinearFamily (q ≫ f) (q ≫ g) :=
  ModuleObjCat.composeLinearFamily_reindex q f g

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) (g : T ⟶ ModuleObjCat.linearHom N P)
    (h : T ⟶ ModuleObjCat.linearHom P Q) :
    ModuleObjCat.composeLinearFamily (ModuleObjCat.composeLinearFamily f g) h =
      ModuleObjCat.composeLinearFamily f (ModuleObjCat.composeLinearFamily g h) :=
  ModuleObjCat.composeLinearFamily_assoc f g h

example {T : C} (q : T ⟶ 𝟙_ C) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M M x (q ≫ ModuleObjCat.linearHomIdentity M) = x :=
  ModuleObjCat.linearHomIdentity_value M q x

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) :
    ModuleObjCat.composeLinearFamily (toUnit T ≫ ModuleObjCat.linearHomIdentity M) f = f :=
  ModuleObjCat.composeLinearFamily_id_left f

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) :
    ModuleObjCat.composeLinearFamily f (toUnit T ≫ ModuleObjCat.linearHomIdentity N) = f :=
  ModuleObjCat.composeLinearFamily_id_right f

example {T : C} (f₁ f₂ : T ⟶ ModuleObjCat.linearHom M N) (g : T ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.composeLinearFamily (lift f₁ f₂ ≫ ModuleObjCat.linearHomAdd M N) g =
      lift (ModuleObjCat.composeLinearFamily f₁ g) (ModuleObjCat.composeLinearFamily f₂ g) ≫
        ModuleObjCat.linearHomAdd M P :=
  ModuleObjCat.composeLinearFamily_add_left f₁ f₂ g

example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) (g₁ g₂ : T ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.composeLinearFamily f (lift g₁ g₂ ≫ ModuleObjCat.linearHomAdd N P) =
      lift (ModuleObjCat.composeLinearFamily f g₁) (ModuleObjCat.composeLinearFamily f g₂) ≫
        ModuleObjCat.linearHomAdd M P :=
  ModuleObjCat.composeLinearFamily_add_right f g₁ g₂

/-- Composing with the identity on both sides returns the family; the classified identity
evaluates every vector to itself. -/
example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M N x
      (ModuleObjCat.composeLinearFamily (toUnit T ≫ ModuleObjCat.linearHomIdentity M)
        (ModuleObjCat.composeLinearFamily f (toUnit T ≫ ModuleObjCat.linearHomIdentity N))) =
      ModuleObjCat.evaluationPoints M N x f := by
  rw [ModuleObjCat.composeLinearFamily_id_left, ModuleObjCat.composeLinearFamily_id_right]

end Ring

section Commutative

variable [MonoidalClosed C] [HasEqualizers C] {R : C} [CommRingObj R] {M N P : ModuleObjCat R}

example {T : C} (c : T ⟶ R) (f : T ⟶ ModuleObjCat.linearHom M N)
    (g : T ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.composeLinearFamily (lift c f ≫ ModuleObjCat.linearHomSMul M N) g =
      lift c (ModuleObjCat.composeLinearFamily f g) ≫ ModuleObjCat.linearHomSMul M P :=
  ModuleObjCat.composeLinearFamily_smul_left c f g

example {T : C} (c : T ⟶ R) (f : T ⟶ ModuleObjCat.linearHom M N)
    (g : T ⟶ ModuleObjCat.linearHom N P) :
    ModuleObjCat.composeLinearFamily f (lift c g ≫ ModuleObjCat.linearHomSMul N P) =
      lift c (ModuleObjCat.composeLinearFamily f g) ≫ ModuleObjCat.linearHomSMul M P :=
  ModuleObjCat.composeLinearFamily_smul_right c f g

/-- Scaling either factor by `c` scales the composite's value by `c`. -/
example {T : C} (c : T ⟶ R) (f : T ⟶ ModuleObjCat.linearHom M N)
    (g : T ⟶ ModuleObjCat.linearHom N P) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M P x
        (ModuleObjCat.composeLinearFamily (lift c f ≫ ModuleObjCat.linearHomSMul M N) g) =
      ModuleObjCat.evaluationPoints M P x
        (ModuleObjCat.composeLinearFamily f (lift c g ≫ ModuleObjCat.linearHomSMul N P)) := by
  rw [ModuleObjCat.composeLinearFamily_smul_left, ModuleObjCat.composeLinearFamily_smul_right]

end Commutative

section FixedObjects

variable {R : C} [RingObj R] {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M M) (ModuleObjCat.lawRhs M M)]
  [HasEqualizer (ModuleObjCat.lawLhs M N) (ModuleObjCat.lawRhs M N)]
  [HasEqualizer (ModuleObjCat.lawLhs N N) (ModuleObjCat.lawRhs N N)]

/-- Without Cartesian closed structure, both identity classifiers are units for a family. -/
example {T : C} (f : T ⟶ ModuleObjCat.linearHom M N) :
    ModuleObjCat.composeLinearFamily (toUnit T ≫ ModuleObjCat.linearHomIdentity M)
        (ModuleObjCat.composeLinearFamily f (toUnit T ≫ ModuleObjCat.linearHomIdentity N)) =
      f := by
  rw [ModuleObjCat.composeLinearFamily_id_right, ModuleObjCat.composeLinearFamily_id_left]

/-- The composite of the identity with itself evaluates every generalized vector to itself. -/
example {T : C} (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M M x
      (ModuleObjCat.composeLinearFamily (toUnit T ≫ ModuleObjCat.linearHomIdentity M)
        (toUnit T ≫ ModuleObjCat.linearHomIdentity M)) = x := by
  rw [ModuleObjCat.composeLinearFamily_value, ModuleObjCat.linearHomIdentity_value,
    ModuleObjCat.linearHomIdentity_value]

end FixedObjects

end LinearHomModuleCompositionTest
