/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosRightExactConnecting

/-!
# Mixed source and target coefficients for the original right-exact boundary

An arbitrary original tower coefficient followed by a transformation of
right-exact target functors retains the original product/cokernel comparison.
The mixed connecting square follows from that comparison, the original
connecting naturality and the right-exact connecting law. Only the final
mapped target sequence must be certified short exact; no intermediate
image-sequence exactness or invertibility of either coefficient is imposed.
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
    (H J : C ⥤ D) [H.Additive] [J.Additive]
    [PreservesFiniteColimits H] [PreservesFiniteColimits J] (τ : H ⟶ J)

/-- The original cokernel comparison retains the mixed tower/target coefficient order. -/
@[reassoc]
theorem sequentialRoosCokernelComparison_mixed {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    SequentialRoos.cokernelComparison H A ≫
        sequentialLimOneMap (Functor.whiskerRight α H ≫ Functor.whiskerLeft B τ) =
      H.map (sequentialLimOneMap α) ≫ τ.app (sequentialLimOne B) ≫
        SequentialRoos.cokernelComparison J B := by
  rw [sequentialLimOneMap_comp, ← Category.assoc,
    ← SequentialRoos.cokernelComparison_naturality H α, Category.assoc,
    ← SequentialRoos.cokernelComparison_transformation τ B]

local notation "postJ" => (Functor.whiskeringRight ℕᵒᵖ C D).obj J

local instance : postJ.PreservesZeroMorphisms where
  map_zero A B := by
    apply NatTrans.ext
    funext n
    change J.map (0 : A.obj n ⟶ B.obj n) = 0
    exact J.map_zero

/-- Mixed coefficients preserve the original positive boundary through its native comparisons. -/
@[reassoc]
theorem sequentialRoosConnecting_mixed_rightExact
    {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (hTJ : (T.map postJ).ShortExact) :
    H.map (sequentialRoosConnecting S hS) ≫ SequentialRoos.cokernelComparison H S.X₁ ≫
        sequentialLimOneMap
          (Functor.whiskerRight μ.τ₁ H ≫ Functor.whiskerLeft T.X₁ τ) =
      H.map (limMap μ.τ₃) ≫ τ.app (limit T.X₃) ≫ limit.post T.X₃ J ≫
        sequentialRoosConnecting (T.map postJ) hTJ := by
  calc
    _ = H.map (sequentialRoosConnecting S hS) ≫ H.map (sequentialLimOneMap μ.τ₁) ≫
        τ.app (sequentialLimOne T.X₁) ≫ SequentialRoos.cokernelComparison J T.X₁ := by
      rw [sequentialRoosCokernelComparison_mixed]
    _ = H.map (sequentialRoosConnecting S hS ≫ sequentialLimOneMap μ.τ₁) ≫
        τ.app (sequentialLimOne T.X₁) ≫ SequentialRoos.cokernelComparison J T.X₁ := by
      simp only [H.map_comp, Category.assoc]
    _ = H.map (limMap μ.τ₃) ≫ H.map (sequentialRoosConnecting T hT) ≫
        τ.app (sequentialLimOne T.X₁) ≫ SequentialRoos.cokernelComparison J T.X₁ := by
      rw [sequentialRoosConnecting_naturality μ hS hT, H.map_comp, Category.assoc]
    _ = H.map (limMap μ.τ₃) ≫ τ.app (limit T.X₃) ≫
        J.map (sequentialRoosConnecting T hT) ≫ SequentialRoos.cokernelComparison J T.X₁ := by
      rw [← Category.assoc (H.map (sequentialRoosConnecting T hT)),
        τ.naturality, Category.assoc]
    _ = _ := by rw [sequentialRoosConnecting_rightExact J T hT hTJ]

/-- Transformations of right-exact targets preserve the same original source boundary. -/
@[reassoc]
theorem sequentialRoosConnecting_target_rightExact
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) (hSJ : (S.map postJ).ShortExact) :
    H.map (sequentialRoosConnecting S hS) ≫ SequentialRoos.cokernelComparison H S.X₁ ≫
        sequentialLimOneMap (Functor.whiskerLeft S.X₁ τ) =
      τ.app (limit S.X₃) ≫ limit.post S.X₃ J ≫
        sequentialRoosConnecting (S.map postJ) hSJ := by
  have hid : limMap (𝟙 S.X₃) = 𝟙 (limit S.X₃) :=
    (lim (J := ℕᵒᵖ) (C := C)).map_id S.X₃
  simpa only [ShortComplex.id_τ₁, ShortComplex.id_τ₃, Functor.map_id,
    Category.id_comp, Functor.whiskerRight_id', hid] using
    sequentialRoosConnecting_mixed_rightExact H J τ (𝟙 S) hS hS hSJ

end CategoryTheory.Limits
