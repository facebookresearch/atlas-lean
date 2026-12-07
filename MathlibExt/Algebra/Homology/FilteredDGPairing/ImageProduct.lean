/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import MathlibExt.CategoryTheory.Monoidal.TensorCokernel
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers

/-!
# Products on actual cohomology images

Suppose maps `f,g,h` carry two coefficient objects and their product
object into three ambient objects. A product square on those original
maps implies a product on their canonical images. The output factor
is the kernel lift through `ker(coker(h))`. Its equation is detected by
the tensor of the two epic image projections.

This is the image step for a multiplicative cohomology filtration.
Only tensor preservation of coequalizers is used; preservation of
kernels by tensoring is unnecessary.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.Abelian.FilteredDGImages

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]

private instance tensorLeft_preservesEpimorphisms (X : C) :
    (tensorLeft X).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorLeft X)

private instance tensorRight_preservesEpimorphisms (X : C) :
    (tensorRight X).PreservesEpimorphisms :=
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels (tensorRight X)

variable {A B E X Y Z : C} (f : A ⟶ X) (g : B ⟶ Y) (h : E ⟶ Z)
  (ambient : X ⊗ Y ⟶ Z) (local : A ⊗ B ⟶ E)
  (square : (f ⊗ₘ g) ≫ ambient = local ≫ h)

/-- The ambient product of image inclusions vanishes in the output cokernel. -/
theorem imageProduct_cokernel_zero :
    (Abelian.image.ι f ⊗ₘ Abelian.image.ι g) ≫ ambient ≫ cokernel.π h = 0 := by
  letI : Epi (Abelian.factorThruImage f ⊗ₘ Abelian.factorThruImage g) :=
    epi_tensorHom_of_preservesEpimorphisms
  apply (cancel_epi (Abelian.factorThruImage f ⊗ₘ Abelian.factorThruImage g)).1
  simp only [comp_zero]
  calc
    _ = (f ⊗ₘ g) ≫ ambient ≫ cokernel.π h := by
      rw [tensorHom_comp_tensorHom_assoc, Abelian.image.fac, Abelian.image.fac]
    _ = local ≫ h ≫ cokernel.π h := by
      rw [← Category.assoc, square, Category.assoc]
    _ = 0 := by rw [cokernel.condition, comp_zero]

/-- The image product is constructed from the original square by a native kernel lift. -/
def imageProduct : Abelian.image f ⊗ Abelian.image g ⟶ Abelian.image h :=
  kernel.lift (cokernel.π h)
    ((Abelian.image.ι f ⊗ₘ Abelian.image.ι g) ≫ ambient)
    (imageProduct_cokernel_zero f g h ambient local square)

/-- Inclusion of the constructed image product recovers the ambient product. -/
@[reassoc (attr := simp)]
theorem imageProduct_inclusion :
    imageProduct f g h ambient local square ≫ Abelian.image.ι h =
      (Abelian.image.ι f ⊗ₘ Abelian.image.ι g) ≫ ambient :=
  kernel.lift_ι _ _ _

/-- Original local elements give the same image product under the canonical projections. -/
@[reassoc]
theorem imageProduct_representatives :
    (Abelian.factorThruImage f ⊗ₘ Abelian.factorThruImage g) ≫
        imageProduct f g h ambient local square =
      local ≫ Abelian.factorThruImage h := by
  apply (cancel_mono (Abelian.image.ι h)).1
  simpa only [Category.assoc, imageProduct_inclusion,
    tensorHom_comp_tensorHom_assoc, Abelian.image.fac] using square

end CategoryTheory.Abelian.FilteredDGImages
