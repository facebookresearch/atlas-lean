/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosPrimitiveCover
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosCokernelComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosLimitComparison

/-!
# Right-exact target transport of the original Roos connecting map

An additive right-exact target functor maps the original epimorphic primitive
cover to an epimorphic cover. Canonical product comparisons carry its actual
primitive and kernel coefficient to the mapped towers. If the actual mapped
sequence is short exact, native positive connecting specifications give the
original connecting square. Preservation of countable products or global
left exactness of the target functor is not required.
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
    (H : C ⥤ D) [H.Additive] [PreservesFiniteColimits H]

private theorem map_epi {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (H.map f) := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel f)
  let c := CokernelCofork.ofπ f (kernel.condition f)
  have hc : IsColimit c := hS.gIsCokernel
  have hm := c.mapIsColimit hc H
  exact epi_of_isColimit_cofork hm

variable (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)

local notation "post" => (Functor.whiskeringRight ℕᵒᵖ C D).obj H

local instance : post.PreservesZeroMorphisms where
  map_zero A B := by
    apply NatTrans.ext
    funext n
    change H.map (0 : A.obj n ⟶ B.obj n) = 0
    exact H.map_zero

local notation "T" => S.map post
local notation "e" => sequentialRoosPrimitiveCover S
local notation "x₂" => sequentialRoosPrimitiveLift S
local notation "x₁" => sequentialRoosPrimitiveCoefficient S hS

private theorem mappedPrimitive_quotient :
    (H.map x₂ ≫ SequentialRoos.productComparison H S.X₂) ≫ sequentialProductMap T.g =
      (H.map e ≫ limit.post S.X₃ H) ≫ sequentialLimitToProduct T.X₃ := by
  change (H.map x₂ ≫ SequentialRoos.productComparison H S.X₂) ≫
      sequentialProductMap (Functor.whiskerRight S.g H) = _
  calc
    _ = H.map x₂ ≫ H.map (sequentialProductMap S.g) ≫
        SequentialRoos.productComparison H S.X₃ := by
      rw [Category.assoc, ← SequentialRoos.productComparison_naturality H S.g]
    _ = H.map (x₂ ≫ sequentialProductMap S.g) ≫
        SequentialRoos.productComparison H S.X₃ := by rw [H.map_comp, Category.assoc]
    _ = H.map (e ≫ sequentialLimitToProduct S.X₃) ≫
        SequentialRoos.productComparison H S.X₃ := by rw [sequentialRoosPrimitiveLift_g]
    _ = H.map e ≫ (H.map (sequentialLimitToProduct S.X₃) ≫
        SequentialRoos.productComparison H S.X₃) := by rw [H.map_comp, Category.assoc]
    _ = _ := by rw [← SequentialRoos.limitPost_toProduct, ← Category.assoc]

private theorem mappedPrimitive_difference :
    (H.map x₁ ≫ SequentialRoos.productComparison H S.X₁) ≫ sequentialProductMap T.f =
      (H.map x₂ ≫ SequentialRoos.productComparison H S.X₂) ≫ sequentialDifference T.X₂ := by
  change (H.map x₁ ≫ SequentialRoos.productComparison H S.X₁) ≫
      sequentialProductMap (Functor.whiskerRight S.f H) = _
  calc
    _ = H.map x₁ ≫ H.map (sequentialProductMap S.f) ≫
        SequentialRoos.productComparison H S.X₂ := by
      rw [Category.assoc, ← SequentialRoos.productComparison_naturality H S.f]
    _ = H.map (x₁ ≫ sequentialProductMap S.f) ≫
        SequentialRoos.productComparison H S.X₂ := by rw [H.map_comp, Category.assoc]
    _ = H.map (x₂ ≫ sequentialDifference S.X₂) ≫
        SequentialRoos.productComparison H S.X₂ := by
      rw [sequentialRoosPrimitiveCoefficient_f]
    _ = H.map x₂ ≫ (H.map (sequentialDifference S.X₂) ≫
        SequentialRoos.productComparison H S.X₂) := by rw [H.map_comp, Category.assoc]
    _ = _ := by rw [SequentialRoos.productComparison_difference, ← Category.assoc]

/-- The original connecting square needs right exactness and the actual mapped sequence's SES. -/
@[reassoc]
theorem sequentialRoosConnecting_rightExact (hT : T.ShortExact) :
    H.map (sequentialRoosConnecting S hS) ≫ SequentialRoos.cokernelComparison H S.X₁ =
      limit.post S.X₃ H ≫ sequentialRoosConnecting T hT := by
  haveI : Epi e := sequentialRoosPrimitiveCover_epi S hS
  haveI : Epi (H.map e) := map_epi H e
  have ht := sequentialRoosConnecting_eq T hT
    (H.map e ≫ limit.post S.X₃ H)
    (H.map x₂ ≫ SequentialRoos.productComparison H S.X₂)
    (H.map x₁ ≫ SequentialRoos.productComparison H S.X₁)
    (mappedPrimitive_quotient H S) (mappedPrimitive_difference H S hS)
  apply (cancel_epi (H.map e)).1
  calc
    _ = H.map (e ≫ sequentialRoosConnecting S hS) ≫
        SequentialRoos.cokernelComparison H S.X₁ := by rw [H.map_comp, Category.assoc]
    _ = H.map x₁ ≫ (H.map (sequentialLimOneπ S.X₁) ≫
        SequentialRoos.cokernelComparison H S.X₁) := by
      rw [sequentialRoosPrimitiveCover_connecting, H.map_comp, Category.assoc]
    _ = (H.map x₁ ≫ SequentialRoos.productComparison H S.X₁) ≫
        sequentialLimOneπ T.X₁ := by rw [SequentialRoos.cokernelComparison_π, ← Category.assoc]
    _ = (H.map e ≫ limit.post S.X₃ H) ≫ sequentialRoosConnecting T hT := ht.symm
    _ = _ := Category.assoc _ _ _

end CategoryTheory.Limits
