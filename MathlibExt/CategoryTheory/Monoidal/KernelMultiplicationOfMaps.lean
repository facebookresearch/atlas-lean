/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Kernel multiplication from specified ambient maps

Let C be preadditive and monoidal, with additive tensor. Two specified maps
μA : A ⊗ A → A and μB : B ⊗ B → B preserve a morphism ε : A → B. Their
restriction to the native kernel has the original inclusion characteristic.
Associativity requires only the stated associativity equation for μA.
Coefficient squares and additive lax monoidal functors preserve these products.

Only the specified kernels are used. No unit or monoid structure on A, B, or
the kernel is an input. The functor comparison is a morphism in general, and
becomes an isomorphism when the functor preserves the specified kernel diagram.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory.MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]
variable {A B : C}

/-- Restrict two specified multiplication maps to the original kernel. -/
def kernelMulOf (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B) (ε : A ⟶ B) [HasKernel ε]
    (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB) : kernel ε ⊗ kernel ε ⟶ kernel ε :=
  kernel.lift ε (((kernel.ι ε) ⊗ₘ (kernel.ι ε)) ≫ μA) (by
    rw [Category.assoc, hε, ← Category.assoc, tensorHom_comp_tensorHom]
    simp only [kernel.condition, MonoidalPreadditive.zero_tensor, zero_comp])

/-- The product retains the specified ambient multiplication before inclusion. -/
@[reassoc (attr := simp)]
theorem kernelMulOf_ι (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) [HasKernel ε] (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB) :
    kernelMulOf μA μB ε hε ≫ kernel.ι ε =
      ((kernel.ι ε) ⊗ₘ (kernel.ι ε)) ≫ μA :=
  kernel.lift_ι _ _ _

/-- Actual ambient associativity restricts through the same monic inclusion. -/
theorem kernelMulOf_assoc (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) [HasKernel ε] (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB)
    (hassoc : (μA ▷ A) ≫ μA = (α_ A A A).hom ≫ (A ◁ μA) ≫ μA) :
    (kernelMulOf μA μB ε hε ▷ kernel ε) ≫ kernelMulOf μA μB ε hε =
      (α_ (kernel ε) (kernel ε) (kernel ε)).hom ≫
        (kernel ε ◁ kernelMulOf μA μB ε hε) ≫ kernelMulOf μA μB ε hε := by
  apply (cancel_mono (kernel.ι ε)).1
  have h := congrArg
    (fun f : (A ⊗ A) ⊗ A ⟶ A =>
      (((kernel.ι ε) ⊗ₘ (kernel.ι ε)) ⊗ₘ (kernel.ι ε)) ≫ f) hassoc
  simpa only [Category.assoc, ← id_tensorHom, ← tensorHom_id, kernelMulOf_ι,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
    associator_naturality_assoc, Category.id_comp, Category.comp_id] using h

/-- Zero ambient multiplication induces zero multiplication on a possibly nonzero kernel. -/
@[simp]
theorem kernelMulOf_zero (μB : B ⊗ B ⟶ B) (ε : A ⟶ B) [HasKernel ε]
    (hε : (0 : A ⊗ A ⟶ A) ≫ ε = (ε ⊗ₘ ε) ≫ μB) :
    kernelMulOf 0 μB ε hε = 0 := by
  apply (cancel_mono (kernel.ι ε)).1
  simp only [kernelMulOf_ι, comp_zero, zero_comp]

variable {A₁ B₁ A₂ B₂ : C}

/-- Only the first leg of the coefficient square must preserve the specified products. -/
theorem kernelMulOf_map
    (μA₁ : A₁ ⊗ A₁ ⟶ A₁) (μB₁ : B₁ ⊗ B₁ ⟶ B₁)
    (μA₂ : A₂ ⊗ A₂ ⟶ A₂) (μB₂ : B₂ ⊗ B₂ ⟶ B₂)
    (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂) [HasKernel ε₁] [HasKernel ε₂]
    (hε₁ : μA₁ ≫ ε₁ = (ε₁ ⊗ₘ ε₁) ≫ μB₁)
    (hε₂ : μA₂ ≫ ε₂ = (ε₂ ⊗ₘ ε₂) ≫ μB₂)
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (hα : μA₁ ≫ α = (α ⊗ₘ α) ≫ μA₂) :
    kernelMulOf μA₁ μB₁ ε₁ hε₁ ≫ kernel.map ε₁ ε₂ α β h =
      ((kernel.map ε₁ ε₂ α β h) ⊗ₘ (kernel.map ε₁ ε₂ α β h)) ≫
        kernelMulOf μA₂ μB₂ ε₂ hε₂ := by
  apply (cancel_mono (kernel.ι ε₂)).1
  simp only [Category.assoc, kernel.lift_ι, kernelMulOf_ι, kernelMulOf_ι_assoc]
  rw [hα]
  simp only [tensorHom_comp_tensorHom_assoc, kernel.lift_ι]

section Functor

universe uD vD

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D]
variable (F : C ⥤ D) [F.LaxMonoidal] [F.Additive]

private theorem map_specified_mul_assoc (μA : A ⊗ A ⟶ A)
    (hassoc : (μA ▷ A) ≫ μA = (α_ A A A).hom ≫ (A ◁ μA) ≫ μA) :
    ((Functor.LaxMonoidal.μ F A A ≫ F.map μA) ▷ F.obj A) ≫
        (Functor.LaxMonoidal.μ F A A ≫ F.map μA) =
      (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫
        (F.obj A ◁ (Functor.LaxMonoidal.μ F A A ≫ F.map μA)) ≫
          (Functor.LaxMonoidal.μ F A A ≫ F.map μA) := by
  simp_rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [← F.map_comp, hassoc, F.map_comp, F.map_comp]
  simp

/-- The lax tensorator sends the actual multiplication equation to the mapped objects. -/
theorem map_kernelMulOf_condition (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB) :
    (Functor.LaxMonoidal.μ F A A ≫ F.map μA) ≫ F.map ε =
      ((F.map ε) ⊗ₘ (F.map ε)) ≫ (Functor.LaxMonoidal.μ F B B ≫ F.map μB) := by
  rw [Category.assoc, ← F.map_comp, hε, F.map_comp]
  exact (Functor.LaxMonoidal.μ_natural_assoc F ε ε (F.map μB)).symm

/-- The mapped kernel product is associative from the original ambient equation.
The source kernel and preservation of its diagram are not required. -/
theorem kernelMulOf_mapFunctor_assoc (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) [HasKernel (F.map ε)] (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB)
    (hassoc : (μA ▷ A) ≫ μA = (α_ A A A).hom ≫ (A ◁ μA) ≫ μA) :
    let μK := kernelMulOf (Functor.LaxMonoidal.μ F A A ≫ F.map μA)
      (Functor.LaxMonoidal.μ F B B ≫ F.map μB) (F.map ε)
      (map_kernelMulOf_condition F μA μB ε hε)
    (μK ▷ kernel (F.map ε)) ≫ μK =
      (α_ (kernel (F.map ε)) (kernel (F.map ε)) (kernel (F.map ε))).hom ≫
        (kernel (F.map ε) ◁ μK) ≫ μK := by
  dsimp only
  exact kernelMulOf_assoc (Functor.LaxMonoidal.μ F A A ≫ F.map μA)
    (Functor.LaxMonoidal.μ F B B ≫ F.map μB) (F.map ε)
    (map_kernelMulOf_condition F μA μB ε hε) (map_specified_mul_assoc F μA hassoc)

/-- The native comparison preserves the specified products without kernel preservation. -/
theorem kernelMulOf_kernelComparison (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) [HasKernel ε] [HasKernel (F.map ε)]
    (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB) :
    Functor.LaxMonoidal.μ F (kernel ε) (kernel ε) ≫ F.map (kernelMulOf μA μB ε hε) ≫
        kernelComparison ε F =
      ((kernelComparison ε F) ⊗ₘ (kernelComparison ε F)) ≫
        kernelMulOf (Functor.LaxMonoidal.μ F A A ≫ F.map μA)
          (Functor.LaxMonoidal.μ F B B ≫ F.map μB) (F.map ε)
          (map_kernelMulOf_condition F μA μB ε hε) := by
  apply (cancel_mono (kernel.ι (F.map ε))).1
  simp only [Category.assoc, kernelComparison_comp_ι, kernelMulOf_ι]
  rw [← F.map_comp, kernelMulOf_ι, F.map_comp]
  simp only [tensorHom_comp_tensorHom_assoc, kernelComparison_comp_ι]
  exact (Functor.LaxMonoidal.μ_natural_assoc F (kernel.ι ε) (kernel.ι ε)
    (F.map μA)).symm

/-- Preserving the specified kernel diagram earns the product comparison isomorphism. -/
theorem kernelMulOf_mapFunctor (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) [HasKernel ε] [HasKernel (F.map ε)]
    [PreservesLimit (parallelPair ε 0) F] (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB) :
    Functor.LaxMonoidal.μ F (kernel ε) (kernel ε) ≫ F.map (kernelMulOf μA μB ε hε) ≫
        (PreservesKernel.iso F ε).hom =
      (((PreservesKernel.iso F ε).hom) ⊗ₘ ((PreservesKernel.iso F ε).hom)) ≫
        kernelMulOf (Functor.LaxMonoidal.μ F A A ≫ F.map μA)
          (Functor.LaxMonoidal.μ F B B ≫ F.map μB) (F.map ε)
          (map_kernelMulOf_condition F μA μB ε hε) := by
  simpa only [PreservesKernel.iso_hom] using
    kernelMulOf_kernelComparison F μA μB ε hε

/-- The earned inverse transports the same product in the reverse direction. -/
theorem kernelMulOf_mapFunctor_inv (μA : A ⊗ A ⟶ A) (μB : B ⊗ B ⟶ B)
    (ε : A ⟶ B) [HasKernel ε] [HasKernel (F.map ε)]
    [PreservesLimit (parallelPair ε 0) F] (hε : μA ≫ ε = (ε ⊗ₘ ε) ≫ μB) :
    kernelMulOf (Functor.LaxMonoidal.μ F A A ≫ F.map μA)
        (Functor.LaxMonoidal.μ F B B ≫ F.map μB) (F.map ε)
        (map_kernelMulOf_condition F μA μB ε hε) ≫ (PreservesKernel.iso F ε).inv =
      (((PreservesKernel.iso F ε).inv) ⊗ₘ ((PreservesKernel.iso F ε).inv)) ≫
        (Functor.LaxMonoidal.μ F (kernel ε) (kernel ε) ≫ F.map (kernelMulOf μA μB ε hε)) := by
  let e := PreservesKernel.iso F ε
  have h := (((e.inv ⊗ₘ e.inv) ≫= kernelMulOf_mapFunctor F μA μB ε hε) =≫ e.inv).symm
  simpa only [e, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id, id_tensorHom, whiskerLeft_id,
    Category.id_comp, Category.comp_id] using h

end Functor

end CategoryTheory.MonoidalCategory
