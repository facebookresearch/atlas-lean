/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosPrimitiveCover
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosProductComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosLimitComparison

/-!
# Actual target maps of the original Roos primitive covers

Canonical product comparisons and the chosen limit cone map an additive
functor's image of the original primitive object to the actual target
pullback. Its projections retain the original primitive and cover maps.
When the mapped sequence is short exact, native kernel uniqueness preserves
the actual coefficient primitive. The construction uses the product
comparisons and the original chosen limit cones under additivity.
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

/-- Target transformations preserve the original chosen-limit cone map. -/
@[reassoc]
theorem sequentialLimitPost_transformation (H J : C ⥤ D) (τ : H ⟶ J) (A : ℕᵒᵖ ⥤ C) :
    limit.post A H ≫ limMap (Functor.whiskerLeft A τ) =
      τ.app (limit A) ≫ limit.post A J := by
  apply limit.hom_ext
  intro n
  calc
    _ = limit.post A H ≫ (limit.π (A ⋙ H) n ≫ τ.app (A.obj n)) := by
      rw [Category.assoc, limMap_π]
    _ = H.map (limit.π A n) ≫ τ.app (A.obj n) := by
      rw [← Category.assoc, limit.post_π]
    _ = τ.app (limit A) ≫ J.map (limit.π A n) := τ.naturality _
    _ = _ := by rw [Category.assoc, limit.post_π]

variable (H : C ⥤ D) [H.Additive]

local notation "post" => (Functor.whiskeringRight ℕᵒᵖ C D).obj H

local instance : post.PreservesZeroMorphisms where
  map_zero A B := by
    apply NatTrans.ext
    funext n
    change H.map (0 : A.obj n ⟶ B.obj n) = 0
    exact H.map_zero

/-- The original mapped primitive and cone projections satisfy the actual target pullback square. -/
theorem sequentialRoosPrimitiveTarget_square (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    (H.map (sequentialRoosPrimitiveLift S) ≫ SequentialRoos.productComparison H S.X₂) ≫
        sequentialProductMap (S.map post).g =
      (H.map (sequentialRoosPrimitiveCover S) ≫ limit.post S.X₃ H) ≫
        sequentialLimitToProduct (S.map post).X₃ := by
  calc
    _ = H.map (sequentialRoosPrimitiveLift S) ≫ H.map (sequentialProductMap S.g) ≫
        SequentialRoos.productComparison H S.X₃ := by
      rw [Category.assoc, ← SequentialRoos.productComparison_naturality H S.g]
    _ = H.map (sequentialRoosPrimitiveLift S ≫ sequentialProductMap S.g) ≫
        SequentialRoos.productComparison H S.X₃ := by
      rw [H.map_comp, Category.assoc]
    _ = H.map (sequentialRoosPrimitiveCover S ≫ sequentialLimitToProduct S.X₃) ≫
        SequentialRoos.productComparison H S.X₃ := by rw [sequentialRoosPrimitiveLift_g]
    _ = H.map (sequentialRoosPrimitiveCover S) ≫
        (H.map (sequentialLimitToProduct S.X₃) ≫ SequentialRoos.productComparison H S.X₃) := by
      rw [H.map_comp, Category.assoc]
    _ = _ := by rw [← SequentialRoos.limitPost_toProduct, ← Category.assoc]

/-- The actual native target-pullback map determined by the two original projections. -/
def sequentialRoosPrimitiveTargetMap (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    H.obj (sequentialRoosPrimitiveObject S) ⟶ sequentialRoosPrimitiveObject (S.map post) :=
  pullback.lift
    (H.map (sequentialRoosPrimitiveLift S) ≫ SequentialRoos.productComparison H S.X₂)
    (H.map (sequentialRoosPrimitiveCover S) ≫ limit.post S.X₃ H)
    (sequentialRoosPrimitiveTarget_square H S)

@[reassoc]
theorem sequentialRoosPrimitiveTargetMap_lift (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    sequentialRoosPrimitiveTargetMap H S ≫ sequentialRoosPrimitiveLift (S.map post) =
      H.map (sequentialRoosPrimitiveLift S) ≫ SequentialRoos.productComparison H S.X₂ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem sequentialRoosPrimitiveTargetMap_cover (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    sequentialRoosPrimitiveTargetMap H S ≫ sequentialRoosPrimitiveCover (S.map post) =
      H.map (sequentialRoosPrimitiveCover S) ≫ limit.post S.X₃ H :=
  pullback.lift_snd _ _ _

/-- Actual mapped-sequence kernel uniqueness retains the original coefficient primitive. -/
@[reassoc]
theorem sequentialRoosPrimitiveTargetMap_coefficient (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) (hT : (S.map post).ShortExact) :
    sequentialRoosPrimitiveTargetMap H S ≫ sequentialRoosPrimitiveCoefficient (S.map post) hT =
      H.map (sequentialRoosPrimitiveCoefficient S hS) ≫
        SequentialRoos.productComparison H S.X₁ := by
  haveI : Mono (sequentialProductMap (S.map post).f) :=
    (sequentialProduct_shortExact (S.map post) hT).mono_f
  apply (cancel_mono (sequentialProductMap (S.map post).f)).1
  calc
    _ = sequentialRoosPrimitiveTargetMap H S ≫ sequentialRoosPrimitiveLift (S.map post) ≫
        sequentialDifference (S.map post).X₂ := by
      rw [Category.assoc, sequentialRoosPrimitiveCoefficient_f]
    _ = H.map (sequentialRoosPrimitiveLift S) ≫ SequentialRoos.productComparison H S.X₂ ≫
        sequentialDifference (S.map post).X₂ := by
      rw [← Category.assoc, sequentialRoosPrimitiveTargetMap_lift, Category.assoc]
    _ = H.map (sequentialRoosPrimitiveLift S) ≫ H.map (sequentialDifference S.X₂) ≫
        SequentialRoos.productComparison H S.X₂ := by
      rw [← SequentialRoos.productComparison_difference]
    _ = H.map (sequentialRoosPrimitiveLift S ≫ sequentialDifference S.X₂) ≫
        SequentialRoos.productComparison H S.X₂ := by
      simp only [H.map_comp, Category.assoc]
    _ = H.map (sequentialRoosPrimitiveCoefficient S hS ≫ sequentialProductMap S.f) ≫
        SequentialRoos.productComparison H S.X₂ := by
      rw [sequentialRoosPrimitiveCoefficient_f]
    _ = H.map (sequentialRoosPrimitiveCoefficient S hS) ≫ H.map (sequentialProductMap S.f) ≫
        SequentialRoos.productComparison H S.X₂ := by
      rw [H.map_comp, Category.assoc]
    _ = _ := by
      rw [SequentialRoos.productComparison_naturality, ← Category.assoc]

end CategoryTheory.Limits
