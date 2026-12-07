/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMAugmentationColimit

/-! # Extending maps between evaluated Eilenberg–Moore bars to the augmentations -/

public noncomputable section

open CategoryTheory Limits SimplicialObject.Augmented

namespace CategoryTheory.Monad

universe v u
variable {C : Type u} [Category.{v} C] {T : Monad C}

private def compositeCocone {A B : T.Algebra}
    (f : (emEvaluatedAugmented A).left ⟶ (emEvaluatedAugmented B).left) :
    Cocone (emEvaluatedAugmented A).left where
  pt := B
  ι := f ≫ (emEvaluatedAugmented B).hom

/-- A simplicial map of the original evaluated bars extends to an augmented map. Its target
component descends the composite of that map with the target augmentation. -/
def emEvaluatedAugmentationExtend {A B : T.Algebra}
    (f : (emEvaluatedAugmented A).left ⟶ (emEvaluatedAugmented B).left) :
    emEvaluatedAugmented A ⟶ emEvaluatedAugmented B where
  left := f
  right := (emEvaluatedAugmentationIsColimit A).desc (compositeCocone f)
  w := by
    apply NatTrans.ext
    funext Δ
    exact ((emEvaluatedAugmentationIsColimit A).fac (compositeCocone f) Δ).symm

/-- On the original evaluated bars, the native functor forgetting the augmentation induces
an equivalence on morphisms. The inverse extends an arbitrary simplicial map by colimit descent. -/
def emEvaluatedAugmentationHomEquiv (A B : T.Algebra) :
    (emEvaluatedAugmented A ⟶ emEvaluatedAugmented B) ≃
      ((emEvaluatedAugmented A).left ⟶ (emEvaluatedAugmented B).left) where
  toFun := (drop (C := T.Algebra)).map
  invFun := emEvaluatedAugmentationExtend
  left_inv g := by
    refine SimplicialObject.Augmented.hom_ext _ _ rfl ?_
    apply (emEvaluatedAugmentationIsColimit A).hom_ext
    intro Δ
    exact ((emEvaluatedAugmentationIsColimit A).fac (compositeCocone g.left) Δ).trans
      (w_app g Δ)
  right_inv _ := rfl

/-- Forgetting the extension gives the original input simplicial map. -/
@[simp]
theorem emEvaluatedAugmentationExtend_left {A B : T.Algebra}
    (f : (emEvaluatedAugmented A).left ⟶ (emEvaluatedAugmented B).left) :
    (emEvaluatedAugmentationExtend f).left = f := by
  unfold emEvaluatedAugmentationExtend
  rfl

end CategoryTheory.Monad
