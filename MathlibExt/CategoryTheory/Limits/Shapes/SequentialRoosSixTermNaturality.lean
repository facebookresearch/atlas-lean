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
  comm₀₁ := by simp only [sequentialRoosKernelMap, kernel.map, kernel.lift_ι]
  comm₁₂ := sequentialProductDifferenceMap_naturality μ
  comm₂₃ := by
    symm
    simp only [sequentialRoosCokernelMap, cokernel.map, cokernel.π_desc]

/-- Native kernel inclusion identifies the right endpoint map with the ACTUAL chosen limMap. -/
@[reassoc]
theorem sequentialRoosKernelRightMap (μ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    (sequentialRoosSnakeMap μ hS hT).f₀.τ₃ ≫ (sequentialRoosKernelRightIso T).hom =
      (sequentialRoosKernelRightIso S).hom ≫ limMap μ.τ₃ := by
  have hk := congrArg ShortComplex.Hom.τ₃ (sequentialRoosSnakeMap μ hS hT).comm₀₁
  change (sequentialRoosSnakeMap μ hS hT).f₀.τ₃ ≫
      (kernel.ι (sequentialProductDifferenceMap T)).τ₃ =
    (kernel.ι (sequentialProductDifferenceMap S)).τ₃ ≫ sequentialProductMap μ.τ₃ at hk
  apply (cancel_mono (sequentialLimitToProduct T.X₃)).1
  rw [Category.assoc, sequentialRoosKernelRightIso_hom_toProduct,
    Category.assoc, ← sequentialLimitToProduct_naturality,
    ← Category.assoc, sequentialRoosKernelRightIso_hom_toProduct]
  exact hk

/-- Native cokernel projection identifies the left endpoint map with the ORIGINAL limOneMap. -/
@[reassoc]
theorem sequentialRoosCokernelLeftMap (μ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    (sequentialRoosSnakeMap μ hS hT).f₃.τ₁ ≫ (sequentialRoosCokernelLeftIso T).hom =
      (sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap μ.τ₁ := by
  have hc := congrArg ShortComplex.Hom.τ₁ (sequentialRoosSnakeMap μ hS hT).comm₂₃.symm
  change (cokernel.π (sequentialProductDifferenceMap S)).τ₁ ≫
      (sequentialRoosSnakeMap μ hS hT).f₃.τ₁ =
    sequentialProductMap μ.τ₁ ≫ (cokernel.π (sequentialProductDifferenceMap T)).τ₁ at hc
  apply (cancel_epi (cokernel.π (sequentialProductDifferenceMap S)).τ₁).1
  rw [← Category.assoc, hc, Category.assoc, sequentialRoosCokernelLeftIso_π,
    ← Category.assoc, sequentialRoosCokernelLeftIso_π, sequentialLimOneπ_comp_map]

/-- Arbitrary coefficients preserve the original native connecting map and actual endpoints. -/
@[reassoc]
theorem sequentialRoosConnecting_naturality (μ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) :
    sequentialRoosConnecting S hS ≫ sequentialLimOneMap μ.τ₁ =
      limMap μ.τ₃ ≫ sequentialRoosConnecting T hT := by
  let f := sequentialRoosSnakeMap μ hS hT
  apply (cancel_epi (sequentialRoosKernelRightIso S).hom).1
  calc
    (sequentialRoosKernelRightIso S).hom ≫
        (sequentialRoosConnecting S hS ≫ sequentialLimOneMap μ.τ₁) =
      (sequentialRoosSnakeInput S hS).δ ≫ (sequentialRoosCokernelLeftIso S).hom ≫
        sequentialLimOneMap μ.τ₁ := by
      rw [← Category.assoc, sequentialRoosConnecting_kernel, Category.assoc]
    _ = (sequentialRoosSnakeInput S hS).δ ≫ f.f₃.τ₁ ≫
        (sequentialRoosCokernelLeftIso T).hom := by rw [← sequentialRoosCokernelLeftMap]
    _ = f.f₀.τ₃ ≫ (sequentialRoosSnakeInput T hT).δ ≫
        (sequentialRoosCokernelLeftIso T).hom := by
      rw [← Category.assoc, ShortComplex.SnakeInput.naturality_δ f, Category.assoc]
    _ = f.f₀.τ₃ ≫ (sequentialRoosKernelRightIso T).hom ≫
        sequentialRoosConnecting T hT := by rw [sequentialRoosConnecting_kernel]
    _ = (sequentialRoosKernelRightIso S).hom ≫ limMap μ.τ₃ ≫
        sequentialRoosConnecting T hT := by
      rw [← Category.assoc, sequentialRoosKernelRightMap, Category.assoc]

end CategoryTheory.Limits
