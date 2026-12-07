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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.ImageProduct
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Naturality of products on images

A commuting square acts on images through the abelian image functor on
the arrow category. Its inclusion and representative equations determine
the action. If three original squares commute with an ambient product,
their image maps commute with the constructed image product.

The product compatibility used here concerns the original objects and
maps. Compatibility after image factorization is a conclusion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.Abelian.FilteredDGImages

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Apply the abelian image functor to an original commuting square. -/
abbrev imageMap {A X A' X' : C} (f : A ⟶ X) (f' : A' ⟶ X')
    (a : A ⟶ A') (x : X ⟶ X') (w : f ≫ x = a ≫ f') :
    Abelian.image f ⟶ Abelian.image f' :=
  Abelian.im.map (Arrow.homMk' a x w.symm)

/-- Image inclusions commute with the original ambient map. -/
@[reassoc (attr := simp)]
theorem imageMap_inclusion {A X A' X' : C} (f : A ⟶ X) (f' : A' ⟶ X')
    (a : A ⟶ A') (x : X ⟶ X') (w : f ≫ x = a ≫ f') :
    imageMap f f' a x w ≫ Abelian.image.ι f' = Abelian.image.ι f ≫ x :=
  kernel.lift_ι _ _ _

/-- The image action agrees with the original square on all representatives. -/
@[reassoc]
theorem imageMap_representatives {A X A' X' : C} (f : A ⟶ X) (f' : A' ⟶ X')
    (a : A ⟶ A') (x : X ⟶ X') (w : f ≫ x = a ≫ f') :
    Abelian.factorThruImage f ≫ imageMap f f' a x w =
      a ≫ Abelian.factorThruImage f' := by
  apply (cancel_mono (Abelian.image.ι f')).1
  simpa only [Category.assoc, imageMap_inclusion, Abelian.image.fac] using w

/-- The original identity square acts by the identity on its image. -/
@[simp]
theorem imageMap_id {A X : C} (f : A ⟶ X) :
    imageMap f f (𝟙 A) (𝟙 X) (by simp) = 𝟙 _ := by
  apply (cancel_mono (Abelian.image.ι f)).1
  simp only [imageMap_inclusion, Category.comp_id, Category.id_comp]

/-- Composable original squares give composable image maps. -/
theorem imageMap_comp {A X A' X' A'' X'' : C}
    (f : A ⟶ X) (f' : A' ⟶ X') (f'' : A'' ⟶ X'')
    (a : A ⟶ A') (x : X ⟶ X') (a' : A' ⟶ A'') (x' : X' ⟶ X'')
    (w : f ≫ x = a ≫ f') (w' : f' ≫ x' = a' ≫ f'') :
    imageMap f f' a x w ≫ imageMap f' f'' a' x' w' =
      imageMap f f'' (a ≫ a') (x ≫ x') (by
        rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) := by
  apply (cancel_mono (Abelian.image.ι f'')).1
  simp only [Category.assoc, imageMap_inclusion, imageMap_inclusion_assoc]

/-- Isomorphisms of original arrows induce the canonical image isomorphism. -/
def imageIso {A X A' X' : C} (f : A ⟶ X) (f' : A' ⟶ X')
    (a : A ≅ A') (x : X ≅ X') (w : f ≫ x.hom = a.hom ≫ f') :
    Abelian.image f ≅ Abelian.image f' :=
  Abelian.im.mapIso (Arrow.isoMk' f f' a x w.symm)

/-- The image isomorphism retains the original inclusion square. -/
@[reassoc (attr := simp)]
theorem imageIso_inclusion {A X A' X' : C} (f : A ⟶ X) (f' : A' ⟶ X')
    (a : A ≅ A') (x : X ≅ X') (w : f ≫ x.hom = a.hom ≫ f') :
    (imageIso f f' a x w).hom ≫ Abelian.image.ι f' =
      Abelian.image.ι f ≫ x.hom :=
  kernel.lift_ι _ _ _

/-- The inverse abelian/categorical image comparison preserves the image inclusion. -/
@[reassoc (attr := simp)]
theorem categoricalImageComparison_inclusion {A X : C} (f : A ⟶ X) :
    (Abelian.imageIsoImage f).inv ≫ Abelian.image.ι f = Limits.image.ι f := by
  apply (cancel_epi (Abelian.imageIsoImage f).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    Abelian.imageIsoImage_hom_comp_image_ι]

/-- An exact original sequence identifies its abelian image with the selected kernel. -/
def exactImageKernelIso (S : ShortComplex C) (hS : S.Exact) :
    Abelian.image S.f ≅ kernel S.g := by
  letI := hS.isIso_imageToKernel'
  exact Abelian.imageIsoImage S.f ≪≫ asIso (imageToKernel' S.f S.g S.zero)

/-- The exactness comparison is an equation of the original image and kernel inclusions. -/
@[reassoc (attr := simp)]
theorem exactImageKernelIso_inclusion (S : ShortComplex C) (hS : S.Exact) :
    (exactImageKernelIso S hS).hom ≫ kernel.ι S.g = Abelian.image.ι S.f := by
  change ((Abelian.imageIsoImage S.f).hom ≫
    imageToKernel' S.f S.g S.zero) ≫ kernel.ι S.g = _
  rw [Category.assoc, imageToKernel', kernel.lift_ι,
    Abelian.imageIsoImage_hom_comp_image_ι]

/-- The inverse exactness comparison retains the same subobject of the middle object. -/
@[reassoc (attr := simp)]
theorem exactImageKernelIso_inv_inclusion (S : ShortComplex C) (hS : S.Exact) :
    (exactImageKernelIso S hS).inv ≫ Abelian.image.ι S.f = kernel.ι S.g := by
  rw [← exactImageKernelIso_inclusion S hS, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

section Products

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {A B E X Y Z A' B' E' X' Y' Z' : C}
  (f : A ⟶ X) (g : B ⟶ Y) (h : E ⟶ Z)
  (f' : A' ⟶ X') (g' : B' ⟶ Y') (h' : E' ⟶ Z')
  (ambient : X ⊗ Y ⟶ Z) (local : A ⊗ B ⟶ E)
  (ambient' : X' ⊗ Y' ⟶ Z') (local' : A' ⊗ B' ⟶ E')
  (square : (f ⊗ₘ g) ≫ ambient = local ≫ h)
  (square' : (f' ⊗ₘ g') ≫ ambient' = local' ≫ h')
  (a : A ⟶ A') (b : B ⟶ B') (e : E ⟶ E')
  (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z')
  (wf : f ≫ x = a ≫ f') (wg : g ≫ y = b ≫ g')
  (wh : h ≫ z = e ≫ h')

/-- The original ambient product square implies the image-product square.
The local products are the supplied original products; their image action
is constructed through the native image inclusions. -/
@[reassoc]
theorem imageProduct_naturality
    (wProduct : (x ⊗ₘ y) ≫ ambient' = ambient ≫ z) :
    (imageMap f f' a x wf ⊗ₘ imageMap g g' b y wg) ≫
        imageProduct f' g' h' ambient' local' square' =
      imageProduct f g h ambient local square ≫ imageMap h h' e z wh := by
  apply (cancel_mono (Abelian.image.ι h')).1
  calc
    _ = (imageMap f f' a x wf ⊗ₘ imageMap g g' b y wg) ≫
        (Abelian.image.ι f' ⊗ₘ Abelian.image.ι g') ≫ ambient' := by
      rw [Category.assoc, imageProduct_inclusion]
    _ = ((Abelian.image.ι f ≫ x) ⊗ₘ (Abelian.image.ι g ≫ y)) ≫ ambient' := by
      rw [tensorHom_comp_tensorHom_assoc, imageMap_inclusion, imageMap_inclusion]
    _ = (Abelian.image.ι f ⊗ₘ Abelian.image.ι g) ≫ ambient ≫ z := by
      rw [← tensorHom_comp_tensorHom_assoc, Category.assoc, wProduct]
    _ = _ := by
      rw [Category.assoc, imageMap_inclusion, ← Category.assoc, imageProduct_inclusion]

end Products
end CategoryTheory.Abelian.FilteredDGImages
