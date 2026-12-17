/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSixTerm

/-!
# Coefficient naturality of the ORIGINAL Roos connecting map

An arbitrary morphism of original short exact tower sequences gives the
canonical product, kernel and cokernel maps. They form a morphism of native
Snake inputs. Original vertical inclusion/quotient characteristics identify
its endpoints with actual limMap and sequentialLimOneMap. Native Snake
naturality therefore gives the original connecting square, with no Mono/Epi
or invertibility assumption on the coefficient morphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
    {S T : ShortComplex (ℕᵒᵖ ⥤ C)}

/-- The original native product functor gives the coefficient morphism of product rows. -/
abbrev sequentialProductRowMap (μ : S ⟶ T) : sequentialProductRow S ⟶ sequentialProductRow T :=
  sequentialProductFunctor.mapShortComplex.map μ

/-- The actual original differences commute with arbitrary product-row coefficients. -/
theorem sequentialProductDifferenceMap_naturality (μ : S ⟶ T) :
    sequentialProductRowMap μ ≫ sequentialProductDifferenceMap T =
      sequentialProductDifferenceMap S ≫ sequentialProductRowMap μ := by
  apply ShortComplex.Hom.ext
  · change sequentialProductMap μ.τ₁ ≫ sequentialDifference T.X₁ =
      sequentialDifference S.X₁ ≫ sequentialProductMap μ.τ₁
    exact sequentialDifference_naturality μ.τ₁
  · change sequentialProductMap μ.τ₂ ≫ sequentialDifference T.X₂ =
      sequentialDifference S.X₂ ≫ sequentialProductMap μ.τ₂
    exact sequentialDifference_naturality μ.τ₂
  · change sequentialProductMap μ.τ₃ ≫ sequentialDifference T.X₃ =
      sequentialDifference S.X₃ ≫ sequentialProductMap μ.τ₃
    exact sequentialDifference_naturality μ.τ₃

/-- The original product square gives the canonical chosen short-complex kernel map. -/
abbrev sequentialRoosKernelMap (μ : S ⟶ T) :
    kernel (sequentialProductDifferenceMap S) ⟶ kernel (sequentialProductDifferenceMap T) :=
  kernel.map _ _ (sequentialProductRowMap μ) (sequentialProductRowMap μ)
    (sequentialProductDifferenceMap_naturality μ).symm

/-- The same original square gives the canonical chosen short-complex cokernel map. -/
abbrev sequentialRoosCokernelMap (μ : S ⟶ T) :
    cokernel (sequentialProductDifferenceMap S) ⟶ cokernel (sequentialProductDifferenceMap T) :=
  cokernel.map _ _ (sequentialProductRowMap μ) (sequentialProductRowMap μ)
    (sequentialProductDifferenceMap_naturality μ).symm

/-- These actual original maps form a native Snake morphism. -/
def sequentialRoosSnakeMap (μ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    sequentialRoosSnakeInput S hS ⟶ sequentialRoosSnakeInput T hT where
  f₀ := sequentialRoosKernelMap μ
  f₁ := sequentialProductRowMap μ
  f₂ := sequentialProductRowMap μ
  f₃ := sequentialRoosCokernelMap μ
  comm₀₁ := by
    change sequentialRoosKernelMap μ ≫ kernel.ι (sequentialProductDifferenceMap T) =
      kernel.ι (sequentialProductDifferenceMap S) ≫ sequentialProductRowMap μ
    simp only [sequentialRoosKernelMap, kernel.map, kernel.lift_ι]
  comm₁₂ := sequentialProductDifferenceMap_naturality μ
  comm₂₃ := by
    change sequentialProductRowMap μ ≫ cokernel.π (sequentialProductDifferenceMap T) =
      cokernel.π (sequentialProductDifferenceMap S) ≫ sequentialRoosCokernelMap μ
    symm
    simp only [sequentialRoosCokernelMap, cokernel.map, cokernel.π_desc]

/-- Native kernel inclusion identifies the right endpoint map with the ACTUAL chosen limMap. -/
@[reassoc]
theorem sequentialRoosKernelRightMap (μ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    (sequentialRoosSnakeMap μ hS hT).f₀.τ₃ ≫ (sequentialRoosKernelRightIso T).hom =
      (sequentialRoosKernelRightIso S).hom ≫ limMap μ.τ₃ := by
  change (sequentialRoosKernelMap μ).τ₃ ≫ (sequentialRoosKernelRightIso T).hom =
    (sequentialRoosKernelRightIso S).hom ≫ limMap μ.τ₃
  have hk := congrArg ShortComplex.Hom.τ₃ (sequentialRoosSnakeMap μ hS hT).comm₀₁
  change (sequentialRoosKernelMap μ).τ₃ ≫
      (kernel.ι (sequentialProductDifferenceMap T)).τ₃ =
    (kernel.ι (sequentialProductDifferenceMap S)).τ₃ ≫ sequentialProductMap μ.τ₃ at hk
  apply (cancel_mono (sequentialLimitToProduct T.X₃)).1
  calc
    ((sequentialRoosKernelMap μ).τ₃ ≫ (sequentialRoosKernelRightIso T).hom) ≫
        sequentialLimitToProduct T.X₃ =
      (sequentialRoosKernelMap μ).τ₃ ≫ (kernel.ι (sequentialProductDifferenceMap T)).τ₃ := by
        rw [Category.assoc, sequentialRoosKernelRightIso_hom_toProduct]
    _ = (kernel.ι (sequentialProductDifferenceMap S)).τ₃ ≫
        sequentialProductMap μ.τ₃ := hk
    _ = ((sequentialRoosKernelRightIso S).hom ≫ limMap μ.τ₃) ≫
        sequentialLimitToProduct T.X₃ := by
      rw [Category.assoc, ← sequentialLimitToProduct_naturality,
        ← Category.assoc, sequentialRoosKernelRightIso_hom_toProduct]

/-- Native cokernel projection identifies the left endpoint map with the ORIGINAL limOneMap. -/
@[reassoc]
theorem sequentialRoosCokernelLeftMap (μ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    (sequentialRoosSnakeMap μ hS hT).f₃.τ₁ ≫ (sequentialRoosCokernelLeftIso T).hom =
      (sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap μ.τ₁ := by
  change (sequentialRoosCokernelMap μ).τ₁ ≫ (sequentialRoosCokernelLeftIso T).hom =
    (sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap μ.τ₁
  have hc := congrArg ShortComplex.Hom.τ₁ (sequentialRoosSnakeMap μ hS hT).comm₂₃.symm
  change (cokernel.π (sequentialProductDifferenceMap S)).τ₁ ≫
      (sequentialRoosCokernelMap μ).τ₁ =
    sequentialProductMap μ.τ₁ ≫ (cokernel.π (sequentialProductDifferenceMap T)).τ₁ at hc
  have hπ : (cokernel.π (sequentialProductDifferenceMap S)).τ₁ =
      sequentialLimOneπ S.X₁ ≫ (sequentialRoosCokernelLeftIso S).inv := by
    apply (cancel_mono (sequentialRoosCokernelLeftIso S).hom).1
    rw [sequentialRoosCokernelLeftIso_π, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  letI : Epi (cokernel.π (sequentialProductDifferenceMap S)).τ₁ := by
    rw [hπ]
    infer_instance
  apply (cancel_epi (cokernel.π (sequentialProductDifferenceMap S)).τ₁).1
  calc
    (cokernel.π (sequentialProductDifferenceMap S)).τ₁ ≫
        ((sequentialRoosCokernelMap μ).τ₁ ≫ (sequentialRoosCokernelLeftIso T).hom) =
      sequentialProductMap μ.τ₁ ≫ sequentialLimOneπ T.X₁ := by
        rw [← Category.assoc, hc, Category.assoc, sequentialRoosCokernelLeftIso_π]
    _ = (cokernel.π (sequentialProductDifferenceMap S)).τ₁ ≫
        ((sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap μ.τ₁) := by
      rw [← Category.assoc, sequentialRoosCokernelLeftIso_π, sequentialLimOneπ_comp_map]

/-- Arbitrary coefficients preserve the original native connecting map and actual endpoints. -/
@[reassoc]
theorem sequentialRoosConnecting_naturality (μ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) :
    sequentialRoosConnecting S hS ≫ sequentialLimOneMap μ.τ₁ =
      limMap μ.τ₃ ≫ sequentialRoosConnecting T hT := by
  let f := sequentialRoosSnakeMap μ hS hT
  let δS : (kernel (sequentialProductDifferenceMap S)).X₃ ⟶
      (cokernel (sequentialProductDifferenceMap S)).X₁ := (sequentialRoosSnakeInput S hS).δ
  let δT : (kernel (sequentialProductDifferenceMap T)).X₃ ⟶
      (cokernel (sequentialProductDifferenceMap T)).X₁ := (sequentialRoosSnakeInput T hT).δ
  have hδ := ShortComplex.SnakeInput.naturality_δ f
  change δS ≫ (sequentialRoosCokernelMap μ).τ₁ =
    (sequentialRoosKernelMap μ).τ₃ ≫ δT at hδ
  have hSδ := sequentialRoosConnecting_kernel S hS
  change (sequentialRoosKernelRightIso S).hom ≫ sequentialRoosConnecting S hS =
    δS ≫ (sequentialRoosCokernelLeftIso S).hom at hSδ
  have hTδ := sequentialRoosConnecting_kernel T hT
  change (sequentialRoosKernelRightIso T).hom ≫ sequentialRoosConnecting T hT =
    δT ≫ (sequentialRoosCokernelLeftIso T).hom at hTδ
  have hC := sequentialRoosCokernelLeftMap μ hS hT
  change (sequentialRoosCokernelMap μ).τ₁ ≫ (sequentialRoosCokernelLeftIso T).hom =
    (sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap μ.τ₁ at hC
  have hK := sequentialRoosKernelRightMap μ hS hT
  change (sequentialRoosKernelMap μ).τ₃ ≫ (sequentialRoosKernelRightIso T).hom =
    (sequentialRoosKernelRightIso S).hom ≫ limMap μ.τ₃ at hK
  apply (cancel_epi (sequentialRoosKernelRightIso S).hom).1
  calc
    (sequentialRoosKernelRightIso S).hom ≫
        (sequentialRoosConnecting S hS ≫ sequentialLimOneMap μ.τ₁) =
      δS ≫ ((sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap μ.τ₁) := by
        rw [← Category.assoc, hSδ, Category.assoc]
    _ = δS ≫ ((sequentialRoosCokernelMap μ).τ₁ ≫
        (sequentialRoosCokernelLeftIso T).hom) := by rw [← hC]
    _ = (δS ≫ (sequentialRoosCokernelMap μ).τ₁) ≫
        (sequentialRoosCokernelLeftIso T).hom := by rw [Category.assoc]
    _ = ((sequentialRoosKernelMap μ).τ₃ ≫ δT) ≫
        (sequentialRoosCokernelLeftIso T).hom := by rw [hδ]
    _ = (sequentialRoosKernelMap μ).τ₃ ≫
        ((sequentialRoosKernelRightIso T).hom ≫ sequentialRoosConnecting T hT) := by
      rw [Category.assoc, ← hTδ]
    _ = ((sequentialRoosKernelMap μ).τ₃ ≫ (sequentialRoosKernelRightIso T).hom) ≫
        sequentialRoosConnecting T hT := by rw [Category.assoc]
    _ = ((sequentialRoosKernelRightIso S).hom ≫ limMap μ.τ₃) ≫
        sequentialRoosConnecting T hT := by rw [hK]
    _ = (sequentialRoosKernelRightIso S).hom ≫
        (limMap μ.τ₃ ≫ sequentialRoosConnecting T hT) := by rw [Category.assoc]

end CategoryTheory.Limits
