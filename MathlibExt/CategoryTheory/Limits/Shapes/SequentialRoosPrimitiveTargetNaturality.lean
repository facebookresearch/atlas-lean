/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosPrimitiveTarget

/-!
# Source and target naturality of the original primitive pullbacks

The actual primitive target map commutes with arbitrary morphisms of the
original tower sequences and with transformations of additive target
functors. Both equalities follow from the original product and chosen-limit
projections. They apply to the underlying primitive objects before any
short-exactness certificate is used to read a connecting class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
    [HasExactLimitsOfShape (Discrete ℕ) D] [HasLimitsOfShape ℕᵒᵖ D]
    (H : C ⥤ D) [H.Additive]

local notation "postH" => (Functor.whiskeringRight ℕᵒᵖ C D).obj H

local instance : postH.PreservesZeroMorphisms where
  map_zero A B := by
    apply NatTrans.ext
    funext n
    change H.map (0 : A.obj n ⟶ B.obj n) = 0
    exact H.map_zero

/-- Arbitrary original sequence maps preserve the actual target primitive object. -/
@[reassoc]
theorem sequentialRoosPrimitiveTargetMap_naturality
    {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ T) :
    H.map (sequentialRoosPrimitiveMap μ) ≫ sequentialRoosPrimitiveTargetMap H T =
      sequentialRoosPrimitiveTargetMap H S ≫
        sequentialRoosPrimitiveMap (postH.mapShortComplex.map μ) := by
  apply pullback.hom_ext
  · change
      (H.map (sequentialRoosPrimitiveMap μ) ≫ sequentialRoosPrimitiveTargetMap H T) ≫
          sequentialRoosPrimitiveLift (T.map postH) =
        (sequentialRoosPrimitiveTargetMap H S ≫
          sequentialRoosPrimitiveMap (postH.mapShortComplex.map μ)) ≫
          sequentialRoosPrimitiveLift (T.map postH)
    calc
      _ = H.map (sequentialRoosPrimitiveMap μ) ≫
          H.map (sequentialRoosPrimitiveLift T) ≫
          SequentialRoos.productComparison H T.X₂ := by
        rw [Category.assoc, sequentialRoosPrimitiveTargetMap_lift]
      _ = H.map (sequentialRoosPrimitiveMap μ ≫ sequentialRoosPrimitiveLift T) ≫
          SequentialRoos.productComparison H T.X₂ := by
        simp only [H.map_comp, Category.assoc]
      _ = H.map (sequentialRoosPrimitiveLift S) ≫ H.map (sequentialProductMap μ.τ₂) ≫
          SequentialRoos.productComparison H T.X₂ := by
        rw [sequentialRoosPrimitiveMap_lift, H.map_comp, Category.assoc]
      _ = H.map (sequentialRoosPrimitiveLift S) ≫ SequentialRoos.productComparison H S.X₂ ≫
          sequentialProductMap (Functor.whiskerRight μ.τ₂ H) := by
        rw [SequentialRoos.productComparison_naturality]
      _ = (sequentialRoosPrimitiveTargetMap H S ≫
          sequentialRoosPrimitiveLift (S.map postH)) ≫
          sequentialProductMap (Functor.whiskerRight μ.τ₂ H) := by
        rw [sequentialRoosPrimitiveTargetMap_lift, Category.assoc]
      _ = _ := by
        simp only [Category.assoc, sequentialRoosPrimitiveMap_lift]
  · change
      (H.map (sequentialRoosPrimitiveMap μ) ≫ sequentialRoosPrimitiveTargetMap H T) ≫
          sequentialRoosPrimitiveCover (T.map postH) =
        (sequentialRoosPrimitiveTargetMap H S ≫
          sequentialRoosPrimitiveMap (postH.mapShortComplex.map μ)) ≫
          sequentialRoosPrimitiveCover (T.map postH)
    calc
      _ = H.map (sequentialRoosPrimitiveMap μ) ≫ H.map (sequentialRoosPrimitiveCover T) ≫
          limit.post T.X₃ H := by
        rw [Category.assoc, sequentialRoosPrimitiveTargetMap_cover]
      _ = H.map (sequentialRoosPrimitiveMap μ ≫ sequentialRoosPrimitiveCover T) ≫
          limit.post T.X₃ H := by
        simp only [H.map_comp, Category.assoc]
      _ = H.map (sequentialRoosPrimitiveCover S) ≫ H.map (limMap μ.τ₃) ≫
          limit.post T.X₃ H := by
        rw [sequentialRoosPrimitiveMap_cover, H.map_comp, Category.assoc]
      _ = H.map (sequentialRoosPrimitiveCover S) ≫ limit.post S.X₃ H ≫
          limMap (Functor.whiskerRight μ.τ₃ H) := by
        rw [limit.map_post]
      _ = (sequentialRoosPrimitiveTargetMap H S ≫
          sequentialRoosPrimitiveCover (S.map postH)) ≫
          limMap (Functor.whiskerRight μ.τ₃ H) := by
        rw [sequentialRoosPrimitiveTargetMap_cover, Category.assoc]
      _ = _ := by
        simp only [Category.assoc, sequentialRoosPrimitiveMap_cover]

variable {H} (J : C ⥤ D) [J.Additive] (τ : H ⟶ J)

local notation "postJ" => (Functor.whiskeringRight ℕᵒᵖ C D).obj J

local instance : postJ.PreservesZeroMorphisms where
  map_zero A B := by
    apply NatTrans.ext
    funext n
    change J.map (0 : A.obj n ⟶ B.obj n) = 0
    exact J.map_zero

/-- Transformations of additive targets preserve the same native primitive pullback. -/
@[reassoc]
theorem sequentialRoosPrimitiveTargetMap_transformation
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    τ.app (sequentialRoosPrimitiveObject S) ≫ sequentialRoosPrimitiveTargetMap J S =
      sequentialRoosPrimitiveTargetMap H S ≫
        sequentialRoosPrimitiveMap
          (S.mapNatTrans ((Functor.whiskeringRight ℕᵒᵖ C D).map τ)) := by
  apply pullback.hom_ext
  · change
      (τ.app (sequentialRoosPrimitiveObject S) ≫ sequentialRoosPrimitiveTargetMap J S) ≫
          sequentialRoosPrimitiveLift (S.map postJ) =
        (sequentialRoosPrimitiveTargetMap H S ≫
          sequentialRoosPrimitiveMap
            (S.mapNatTrans ((Functor.whiskeringRight ℕᵒᵖ C D).map τ))) ≫
          sequentialRoosPrimitiveLift (S.map postJ)
    calc
      _ = τ.app (sequentialRoosPrimitiveObject S) ≫ J.map (sequentialRoosPrimitiveLift S) ≫
          SequentialRoos.productComparison J S.X₂ := by
        rw [Category.assoc, sequentialRoosPrimitiveTargetMap_lift]
      _ = H.map (sequentialRoosPrimitiveLift S) ≫ τ.app (sequentialProduct S.X₂) ≫
          SequentialRoos.productComparison J S.X₂ := by
        rw [← Category.assoc, ← τ.naturality, Category.assoc]
      _ = H.map (sequentialRoosPrimitiveLift S) ≫ SequentialRoos.productComparison H S.X₂ ≫
          sequentialProductMap (Functor.whiskerLeft S.X₂ τ) := by
        rw [SequentialRoos.productComparison_transformation]
      _ = (sequentialRoosPrimitiveTargetMap H S ≫
          sequentialRoosPrimitiveLift (S.map postH)) ≫
          sequentialProductMap (Functor.whiskerLeft S.X₂ τ) := by
        rw [sequentialRoosPrimitiveTargetMap_lift, Category.assoc]
      _ = _ := by
        simp only [Category.assoc, sequentialRoosPrimitiveMap_lift]
  · change
      (τ.app (sequentialRoosPrimitiveObject S) ≫ sequentialRoosPrimitiveTargetMap J S) ≫
          sequentialRoosPrimitiveCover (S.map postJ) =
        (sequentialRoosPrimitiveTargetMap H S ≫
          sequentialRoosPrimitiveMap
            (S.mapNatTrans ((Functor.whiskeringRight ℕᵒᵖ C D).map τ))) ≫
          sequentialRoosPrimitiveCover (S.map postJ)
    calc
      _ = τ.app (sequentialRoosPrimitiveObject S) ≫ J.map (sequentialRoosPrimitiveCover S) ≫
          limit.post S.X₃ J := by
        rw [Category.assoc, sequentialRoosPrimitiveTargetMap_cover]
      _ = H.map (sequentialRoosPrimitiveCover S) ≫ τ.app (limit S.X₃) ≫
          limit.post S.X₃ J := by
        rw [← Category.assoc, ← τ.naturality, Category.assoc]
      _ = H.map (sequentialRoosPrimitiveCover S) ≫ limit.post S.X₃ H ≫
          limMap (Functor.whiskerLeft S.X₃ τ) := by
        rw [← sequentialLimitPost_transformation]
      _ = (sequentialRoosPrimitiveTargetMap H S ≫
          sequentialRoosPrimitiveCover (S.map postH)) ≫
          limMap (Functor.whiskerLeft S.X₃ τ) := by
        rw [sequentialRoosPrimitiveTargetMap_cover, Category.assoc]
      _ = _ := by
        simp only [Category.assoc, sequentialRoosPrimitiveMap_cover]

/-- The mixed source/target map retains the original coefficient before its quotient reader. -/
@[reassoc]
theorem sequentialRoosPrimitiveTargetMap_mixed_coefficient
    {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (hTJ : (T.map postJ).ShortExact) :
    (H.map (sequentialRoosPrimitiveMap μ) ≫ τ.app (sequentialRoosPrimitiveObject T) ≫
        sequentialRoosPrimitiveTargetMap J T) ≫
        sequentialRoosPrimitiveCoefficient (T.map postJ) hTJ =
      H.map (sequentialRoosPrimitiveCoefficient S hS) ≫
        SequentialRoos.productComparison H S.X₁ ≫
        sequentialProductMap
          (Functor.whiskerRight μ.τ₁ H ≫ Functor.whiskerLeft T.X₁ τ) := by
  calc
    _ = H.map (sequentialRoosPrimitiveMap μ) ≫ τ.app (sequentialRoosPrimitiveObject T) ≫
        J.map (sequentialRoosPrimitiveCoefficient T hT) ≫
        SequentialRoos.productComparison J T.X₁ := by
      rw [Category.assoc, sequentialRoosPrimitiveTargetMap_coefficient]
    _ = H.map (sequentialRoosPrimitiveMap μ) ≫
        H.map (sequentialRoosPrimitiveCoefficient T hT) ≫ τ.app (sequentialProduct T.X₁) ≫
        SequentialRoos.productComparison J T.X₁ := by
      rw [← Category.assoc (τ.app (sequentialRoosPrimitiveObject T)),
        ← τ.naturality, Category.assoc]
    _ = H.map (sequentialRoosPrimitiveMap μ ≫ sequentialRoosPrimitiveCoefficient T hT) ≫
        τ.app (sequentialProduct T.X₁) ≫ SequentialRoos.productComparison J T.X₁ := by
      simp only [H.map_comp, Category.assoc]
    _ = H.map (sequentialRoosPrimitiveCoefficient S hS) ≫ H.map (sequentialProductMap μ.τ₁) ≫
        τ.app (sequentialProduct T.X₁) ≫ SequentialRoos.productComparison J T.X₁ := by
      rw [sequentialRoosPrimitiveMap_coefficient, H.map_comp, Category.assoc]
    _ = H.map (sequentialRoosPrimitiveCoefficient S hS) ≫ H.map (sequentialProductMap μ.τ₁) ≫
        SequentialRoos.productComparison H T.X₁ ≫
        sequentialProductMap (Functor.whiskerLeft T.X₁ τ) := by
      rw [SequentialRoos.productComparison_transformation]
    _ = H.map (sequentialRoosPrimitiveCoefficient S hS) ≫
        SequentialRoos.productComparison H S.X₁ ≫
        sequentialProductMap (Functor.whiskerRight μ.τ₁ H) ≫
        sequentialProductMap (Functor.whiskerLeft T.X₁ τ) := by
      rw [SequentialRoos.productComparison_naturality]
    _ = _ := by rw [sequentialProductMap_comp]

/-- The actual mixed primitive gives the positive original target connecting class. -/
@[reassoc]
theorem sequentialRoosPrimitiveTargetMap_mixed_connecting
    {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (hTJ : (T.map postJ).ShortExact) :
    (H.map (sequentialRoosPrimitiveMap μ) ≫ τ.app (sequentialRoosPrimitiveObject T) ≫
        sequentialRoosPrimitiveTargetMap J T) ≫
        sequentialRoosPrimitiveCover (T.map postJ) ≫
        sequentialRoosConnecting (T.map postJ) hTJ =
      H.map (sequentialRoosPrimitiveCoefficient S hS) ≫
        SequentialRoos.productComparison H S.X₁ ≫
        sequentialProductMap
          (Functor.whiskerRight μ.τ₁ H ≫ Functor.whiskerLeft T.X₁ τ) ≫
        sequentialLimOneπ (T.map postJ).X₁ := by
  rw [sequentialRoosPrimitiveCover_connecting, ← Category.assoc,
    sequentialRoosPrimitiveTargetMap_mixed_coefficient, Category.assoc]

end CategoryTheory.Limits
