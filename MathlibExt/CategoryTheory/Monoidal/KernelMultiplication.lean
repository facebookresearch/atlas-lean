/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import MathlibExt.CategoryTheory.Monoidal.KernelMultiplicationOfMaps
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Nonunital multiplication on a monoidal coefficient kernel

Let C be a preadditive monoidal category whose tensor is additive. For monoid objects A,B
and a morphism ε : A → B preserving multiplication, its native kernel receives the product
of its two inclusions followed by the multiplication of A. The product is associative and
commutes with the kernel maps of multiplication-compatible coefficient squares.

Only the specified kernels are required. Preservation of the ambient unit by ε is not an
input, and no unit or MonObj instance is assigned to the kernel.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory.MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]
variable {A B : C} [MonObj A] [MonObj B]

/-- Lift the product of two original kernel inclusions to kernel ε. The only condition on ε
is multiplication compatibility; its behavior on the ambient unit is not used. -/
def kernelMul (ε : A ⟶ B) [HasKernel ε]
    (hε : MonObj.mul (X := A) ≫ ε = (ε ⊗ₘ ε) ≫ MonObj.mul (X := B)) :
    kernel ε ⊗ kernel ε ⟶ kernel ε :=
  kernelMulOf (MonObj.mul (X := A)) (MonObj.mul (X := B)) ε hε

/-- The lifted multiplication has the original ambient multiplication as its inclusion
characteristic, for the specified kernel and original multiplication condition. -/
@[reassoc (attr := simp)]
theorem kernelMul_ι (ε : A ⟶ B) [HasKernel ε]
    (hε : MonObj.mul (X := A) ≫ ε = (ε ⊗ₘ ε) ≫ MonObj.mul (X := B)) :
    kernelMul ε hε ≫ kernel.ι ε =
      ((kernel.ι ε) ⊗ₘ (kernel.ι ε)) ≫ MonObj.mul (X := A) :=
  kernelMulOf_ι (MonObj.mul (X := A)) (MonObj.mul (X := B)) ε hε

/-- The native monic kernel inclusion reflects ambient associativity. The result is a
nonunital multiplication law, with the original associator and no additional kernel structure. -/
theorem kernelMul_assoc (ε : A ⟶ B) [HasKernel ε]
    (hε : MonObj.mul (X := A) ≫ ε = (ε ⊗ₘ ε) ≫ MonObj.mul (X := B)) :
    (kernelMul ε hε ▷ kernel ε) ≫ kernelMul ε hε =
      (α_ (kernel ε) (kernel ε) (kernel ε)).hom ≫
        (kernel ε ◁ kernelMul ε hε) ≫ kernelMul ε hε := by
  exact kernelMulOf_assoc (MonObj.mul (X := A)) (MonObj.mul (X := B)) ε hε
    (MonObj.mul_assoc A)

variable {A₁ B₁ A₂ B₂ : C} [MonObj A₁] [MonObj B₁] [MonObj A₂] [MonObj B₂]

/-- A coefficient square induces the native kernel map preserving these nonunital products.
Only α must preserve multiplication; the other leg β needs the original commuting square. -/
theorem kernelMul_map (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
    [HasKernel ε₁] [HasKernel ε₂]
    (hε₁ : MonObj.mul (X := A₁) ≫ ε₁ = (ε₁ ⊗ₘ ε₁) ≫ MonObj.mul (X := B₁))
    (hε₂ : MonObj.mul (X := A₂) ≫ ε₂ = (ε₂ ⊗ₘ ε₂) ≫ MonObj.mul (X := B₂))
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (hα : MonObj.mul (X := A₁) ≫ α = (α ⊗ₘ α) ≫ MonObj.mul (X := A₂)) :
    kernelMul ε₁ hε₁ ≫ kernel.map ε₁ ε₂ α β h =
      ((kernel.map ε₁ ε₂ α β h) ⊗ₘ (kernel.map ε₁ ε₂ α β h)) ≫ kernelMul ε₂ hε₂ := by
  exact kernelMulOf_map (MonObj.mul (X := A₁)) (MonObj.mul (X := B₁))
    (MonObj.mul (X := A₂)) (MonObj.mul (X := B₂)) ε₁ ε₂ hε₁ hε₂ α β h hα

section Functor

universe uD vD

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D]
variable (F : C ⥤ D) [F.LaxMonoidal] [F.Additive]

open scoped CategoryTheory.Obj

/-- An additive lax monoidal functor sends the original multiplication condition to its
native mapped monoid objects. No condition on ε and the ambient units is assumed. -/
theorem map_kernelMul_condition (ε : A ⟶ B)
    (hε : MonObj.mul (X := A) ≫ ε = (ε ⊗ₘ ε) ≫ MonObj.mul (X := B)) :
    MonObj.mul (X := F.obj A) ≫ F.map ε =
      ((F.map ε) ⊗ₘ (F.map ε)) ≫ MonObj.mul (X := F.obj B) := by
  rw [Functor.obj.μ_def, Functor.obj.μ_def]
  exact map_kernelMulOf_condition F (MonObj.mul (X := A)) (MonObj.mul (X := B)) ε hε

/-- If F preserves the actual specified kernel diagram, its native kernel comparison
intertwines the induced nonunital product through the lax tensorator. The comparison is
earned from preservation; no kernel isomorphism or unital structure on either kernel is input. -/
theorem kernelMul_mapFunctor (ε : A ⟶ B) [HasKernel ε] [HasKernel (F.map ε)]
    [PreservesLimit (parallelPair ε 0) F]
    (hε : MonObj.mul (X := A) ≫ ε = (ε ⊗ₘ ε) ≫ MonObj.mul (X := B)) :
    Functor.LaxMonoidal.μ F (kernel ε) (kernel ε) ≫ F.map (kernelMul ε hε) ≫
        (PreservesKernel.iso F ε).hom =
      (((PreservesKernel.iso F ε).hom) ⊗ₘ ((PreservesKernel.iso F ε).hom)) ≫
        kernelMul (F.map ε) (map_kernelMul_condition F ε hε) := by
  simpa only [kernelMul, Functor.obj.μ_def] using
    kernelMulOf_mapFunctor F (MonObj.mul (X := A)) (MonObj.mul (X := B)) ε hε

end Functor

end CategoryTheory.MonoidalCategory
