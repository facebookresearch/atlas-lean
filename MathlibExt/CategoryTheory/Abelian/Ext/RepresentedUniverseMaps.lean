/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RepresentedTransformationSquares

/-!
# Coefficient-universe lifting of represented transformations

Ordinary additive Hom representations lift through the native coefficient lift. Their native
representing maps and source transformations retain their actual original values. Two distinct
coefficient universes can be compared in the common lift, with the same contravariant object
maps and the canonical intrinsic derived-Hom comparisons. Native Ext-size transport preserves
the corresponding represented source maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

universe t w₁ w₂ w v u

namespace CategoryTheory.AdditiveHomRepresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {Z W : C} {G H : C ⥤ AddCommGrpCat.{w}}
  (ρ : AdditiveHomRepresentation Z G) (σ : AdditiveHomRepresentation W H)

/-- Lift an ordinary additive Hom representation through the actual coefficient lift. -/
def liftRepresentation :
    AdditiveHomRepresentation Z (G ⋙ AddCommGrpCat.uliftFunctor.{t, w}) where
  equiv Q := (ρ.equiv Q).trans AddEquiv.ulift.symm
  naturality {Q Q'} f x := congrArg ULift.up (ρ.naturality f x)

/-- The lifted ordinary value is exactly the native lift of the original value. -/
@[simp]
theorem liftRepresentation_apply (Q : C) (x : Z ⟶ Q) :
    (ρ.liftRepresentation :
      AdditiveHomRepresentation Z (G ⋙ AddCommGrpCat.uliftFunctor.{t, w})).equiv Q x =
        ULift.up (ρ.equiv Q x) := rfl

/-- Inverse ordinary representation removes the coefficient lift and retains the same Hom map. -/
@[simp]
theorem liftRepresentation_symm_apply (Q : C) (x : G.obj Q) :
    ((ρ.liftRepresentation :
      AdditiveHomRepresentation Z (G ⋙ AddCommGrpCat.uliftFunctor.{t, w})).equiv Q).symm
        (ULift.up x) = (ρ.equiv Q).symm x := rfl

/-- Coefficient lifting leaves the native Yoneda representing map unchanged. -/
theorem lifted_representingMap (η : G ⟶ H) :
    (ρ.liftRepresentation :
      AdditiveHomRepresentation Z (G ⋙ AddCommGrpCat.uliftFunctor.{t, w})).representingMap
        (σ.liftRepresentation :
          AdditiveHomRepresentation W (H ⋙ AddCommGrpCat.uliftFunctor.{t, w}))
        (Functor.whiskerRight η AddCommGrpCat.uliftFunctor.{t, w}) =
      ρ.representingMap σ η := by
  symm
  apply (ρ.liftRepresentation :
    AdditiveHomRepresentation Z (G ⋙ AddCommGrpCat.uliftFunctor.{t, w})).representingMap_unique
      (σ.liftRepresentation :
        AdditiveHomRepresentation W (H ⋙ AddCommGrpCat.uliftFunctor.{t, w}))
      _ (ρ.representingMap σ η)
  intro Q x
  change ULift.up (η.app Q (ρ.equiv Q x)) =
    ULift.up (σ.equiv Q (ρ.representingMap σ η ≫ x))
  exact congrArg ULift.up (ρ.representingMap_apply σ η Q x)

/-- Source-induced ordinary transformations commute with the actual coefficient lift. -/
theorem lifted_sourceTransformation (a : W ⟶ Z) :
    (ρ.liftRepresentation :
      AdditiveHomRepresentation Z (G ⋙ AddCommGrpCat.uliftFunctor.{t, w})).sourceTransformation
        (σ.liftRepresentation :
          AdditiveHomRepresentation W (H ⋙ AddCommGrpCat.uliftFunctor.{t, w})) a =
      Functor.whiskerRight (ρ.sourceTransformation σ a) AddCommGrpCat.uliftFunctor.{t, w} := by
  apply NatTrans.ext
  funext Q
  apply AddCommGrpCat.ext
  intro x
  cases x with
  | up x => rfl

section Size

variable [HasExt.{w} C] [HasExt.{max t w} C]

/-- Native Ext-size transport retains the actual representing-map precomposition after a
coefficient-universe lift. No equality of selected Ext carriers is assumed. -/
theorem extTransformation_size_lift (η : G ⟶ H) (Q : C) (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    letI : HasDerivedCategory.{max u v} C := HasDerivedCategory.standard C
    Abelian.Ext.sizeEquiv.{max u v, w, max t w, v, u} W Q n
        ((ρ.extTransformation σ η n).app Q x) =
      (((ρ.liftRepresentation :
          AdditiveHomRepresentation Z (G ⋙ AddCommGrpCat.uliftFunctor.{t, w})).extTransformation
          (σ.liftRepresentation :
            AdditiveHomRepresentation W (H ⋙ AddCommGrpCat.uliftFunctor.{t, w}))
          (Functor.whiskerRight η AddCommGrpCat.uliftFunctor.{t, w}) n).app Q)
        (Abelian.Ext.sizeEquiv.{max u v, w, max t w, v, u} Z Q n x) := by
  letI : HasDerivedCategory.{max u v} C := HasDerivedCategory.standard C
  rw [extTransformation_apply, extTransformation_apply, lifted_representingMap]
  rw [Abelian.Ext.sizeEquiv_comp, Abelian.Ext.sizeEquiv_mk₀]

end Size

section CrossUniverse

variable {G₁ : C ⥤ AddCommGrpCat.{w₁}} {G₂ : C ⥤ AddCommGrpCat.{w₂}}
  (ρ₁ : AdditiveHomRepresentation Z G₁) (ρ₂ : AdditiveHomRepresentation W G₂)

/-- Two independently sized coefficient functors have a native additive-Yoneda equivalence for
their actual natural transformations in the common coefficient lift. -/
def commonLiftTransformationEquiv :
    (G₁ ⋙ AddCommGrpCat.uliftFunctor.{w₂, w₁} ⟶
      G₂ ⋙ AddCommGrpCat.uliftFunctor.{w₁, w₂}) ≃+ (W ⟶ Z) :=
  (ρ₁.liftRepresentation :
    AdditiveHomRepresentation Z (G₁ ⋙ AddCommGrpCat.uliftFunctor.{w₂, w₁})).transformationEquiv
      (ρ₂.liftRepresentation :
        AdditiveHomRepresentation W (G₂ ⋙ AddCommGrpCat.uliftFunctor.{w₁, w₂}))

/-- The common-universe native object map retains the explicit ordinary coefficient formula. -/
theorem commonLiftTransformationEquiv_apply
    (η : G₁ ⋙ AddCommGrpCat.uliftFunctor.{w₂, w₁} ⟶
      G₂ ⋙ AddCommGrpCat.uliftFunctor.{w₁, w₂}) (Q : C) (x : Z ⟶ Q) :
    η.app Q (ULift.up (ρ₁.equiv Q x)) =
      ULift.up (ρ₂.equiv Q (ρ₁.commonLiftTransformationEquiv ρ₂ η ≫ x)) :=
  (ρ₁.liftRepresentation :
    AdditiveHomRepresentation Z (G₁ ⋙ AddCommGrpCat.uliftFunctor.{w₂, w₁})).representingMap_apply
      (ρ₂.liftRepresentation :
        AdditiveHomRepresentation W (G₂ ⋙ AddCommGrpCat.uliftFunctor.{w₁, w₂})) η Q x

variable [EnoughInjectives C] [HasExt.{max w₁ w₂} C] [G₁.Additive] [G₂.Additive]

/-- Independently sized represented coefficient functors have the same canonical intrinsic
derived-Hom naturality in their common lift, with the native Ext object map. -/
theorem commonLift_comparison_naturality
    (η : G₁ ⋙ AddCommGrpCat.uliftFunctor.{w₂, w₁} ⟶
      G₂ ⋙ AddCommGrpCat.uliftFunctor.{w₁, w₂}) (Q : C) (n : ℕ)
    (x : Abelian.Ext.{max w₁ w₂} Z Q n) :
    (ρ₂.liftRepresentation :
        AdditiveHomRepresentation W (G₂ ⋙ AddCommGrpCat.uliftFunctor.{w₁, w₂})).comparison Q n
      ((((Abelian.extFunctor.{max w₁ w₂} n).map
        (ρ₁.commonLiftTransformationEquiv ρ₂ η).op).app Q) x) =
      (NatTrans.rightDerived η n).app Q
        ((ρ₁.liftRepresentation :
          AdditiveHomRepresentation Z
            (G₁ ⋙ AddCommGrpCat.uliftFunctor.{w₂, w₁})).comparison Q n x) :=
  (ρ₁.liftRepresentation :
    AdditiveHomRepresentation Z
      (G₁ ⋙ AddCommGrpCat.uliftFunctor.{w₂, w₁})).comparison_transformation_apply
      (ρ₂.liftRepresentation :
        AdditiveHomRepresentation W (G₂ ⋙ AddCommGrpCat.uliftFunctor.{w₁, w₂})) η Q n x

end CrossUniverse
end CategoryTheory.AdditiveHomRepresentation
