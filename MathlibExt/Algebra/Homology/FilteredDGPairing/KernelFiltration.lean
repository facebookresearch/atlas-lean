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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.ImageFiltration
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# The cohomology filtration as kernels of restriction

For a monomorphic cochain diagram, the sequence
`F_a ⟶ F_top ⟶ F_top/F_a` is short exact. Its cohomology exactness
identifies the image of `Hⁿ(F_a)` with the kernel of restriction to
`Hⁿ(F_top/F_a)`. The comparison retains the literal image and kernel
inclusions into total cohomology.

Consequently the DG product on image pieces gives a product on these
restriction kernels. The construction requires neither a spectral
sequence convergence assertion nor exactness of tensoring with kernels.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.FilteredDGImages

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The upper quotient of the actual total cochain complex by one filtration cut. -/
abbrev upperQuotient (J : EInt ⥤ CochainComplex C ℤ) (a : ℤ) : CochainComplex C ℤ :=
  cokernel (J.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))

/-- The actual cut inclusion followed by its canonical cochain quotient. -/
def cochainCutSequence (J : EInt ⥤ CochainComplex C ℤ) (a : ℤ) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (J.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
    (cokernel.π _) (cokernel.condition _)

/-- A monomorphic cochain cut gives the native short exact quotient sequence. -/
theorem cochainCutSequence_shortExact (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f)) (a : ℤ) :
    (cochainCutSequence J a).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := hJ _
  epi_g := by dsimp only [cochainCutSequence]; infer_instance

/-- Restriction of total cohomology to the actual upper quotient. -/
abbrev cohomologyRestriction (J : EInt ⥤ CochainComplex C ℤ) (n a : ℤ) :
    (J.obj ⊤).homology n ⟶ (upperQuotient J a).homology n :=
  HomologicalComplex.homologyMap (cokernel.π
    (J.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))) n

/-- Restriction annihilates the original finite cohomology inclusion. -/
@[reassoc (attr := simp)]
theorem cohomologyToTotal_restriction (J : EInt ⥤ CochainComplex C ℤ) (n a : ℤ) :
    cohomologyToTotal J n a ≫ cohomologyRestriction J n a = 0 := by
  dsimp only [cohomologyToTotal, cohomologyRestriction]
  rw [← HomologicalComplex.homologyMap_comp, cokernel.condition,
    HomologicalComplex.homologyMap_zero]

/-- The original cohomology sequence whose exactness compares the two filtration models. -/
def cohomologyCutSequence (J : EInt ⥤ CochainComplex C ℤ) (n a : ℤ) : ShortComplex C :=
  ShortComplex.mk (cohomologyToTotal J n a) (cohomologyRestriction J n a)
    (cohomologyToTotal_restriction J n a)

/-- The native long exact cohomology sequence proves exactness at total cohomology. -/
theorem cohomologyCutSequence_exact (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f)) (n a : ℤ) :
    (cohomologyCutSequence J n a).Exact :=
  (cochainCutSequence_shortExact J hJ a).homology_exact₂ n

/-- The image filtration equals the restriction-kernel filtration as actual subobjects. -/
theorem cohomologyImageSubobject_eq_kernel (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f)) (n a : ℤ) :
    cohomologyImageSubobject J n a = kernelSubobject (cohomologyRestriction J n a) :=
  (ShortComplex.exact_iff_image_eq_kernel _).mp (cohomologyCutSequence_exact J hJ n a)

/-- The image-to-kernel isomorphism is earned from the actual cochain quotient sequence. -/
def cohomologyImageKernelIso (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f)) (n a : ℤ) :
    cohomologyImage J n a ≅ kernel (cohomologyRestriction J n a) :=
  exactImageKernelIso (cohomologyCutSequence J n a) (cohomologyCutSequence_exact J hJ n a)

/-- Both models give the same literal inclusion into total cohomology. -/
@[reassoc (attr := simp)]
theorem cohomologyImageKernelIso_inclusion (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f)) (n a : ℤ) :
    (cohomologyImageKernelIso J hJ n a).hom ≫ kernel.ι (cohomologyRestriction J n a) =
      Abelian.image.ι (cohomologyToTotal J n a) :=
  exactImageKernelIso_inclusion _ _

/-- The inverse comparison also retains the original inclusion. -/
@[reassoc (attr := simp)]
theorem cohomologyImageKernelIso_inv_inclusion (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f)) (n a : ℤ) :
    (cohomologyImageKernelIso J hJ n a).inv ≫ Abelian.image.ι (cohomologyToTotal J n a) =
      kernel.ι (cohomologyRestriction J n a) :=
  exactImageKernelIso_inv_inclusion _ _

/-- Increasing a cut induces the original map between the two upper quotient complexes. -/
def upperQuotientStep (J : EInt ⥤ CochainComplex C ℤ)
    (a b : ℤ) (hab : a ≤ b) : upperQuotient J a ⟶ upperQuotient J b :=
  cokernel.map (J.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
    (J.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top)))
    (J.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))) (𝟙 _) (by
      rw [Category.comp_id, ← J.map_comp]
      congr 1
      subsingleton)

/-- The ordered upper-quotient map computes on its original cochain projection. -/
@[reassoc (attr := simp)]
theorem upperQuotientStep_projection (J : EInt ⥤ CochainComplex C ℤ)
    (a b : ℤ) (hab : a ≤ b) :
    cokernel.π (J.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))) ≫
        upperQuotientStep J a b hab =
      cokernel.π (J.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) := by
  simp only [upperQuotientStep, cokernel.map, cokernel.π_desc, Category.id_comp]

/-- Ordered upper quotients retain the actual total cohomology restriction. -/
@[reassoc (attr := simp)]
theorem cohomologyRestriction_ordered (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) :
    cohomologyRestriction J n a ≫ HomologicalComplex.homologyMap (upperQuotientStep J a b hab) n =
      cohomologyRestriction J n b := by
  dsimp only [cohomologyRestriction]
  rw [← HomologicalComplex.homologyMap_comp, upperQuotientStep_projection]

/-- The ordered restriction-kernel inclusion is the native map of kernels. -/
def cohomologyKernelStep (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) :
    kernel (cohomologyRestriction J n a) ⟶ kernel (cohomologyRestriction J n b) :=
  kernel.map _ _ (𝟙 _) (HomologicalComplex.homologyMap (upperQuotientStep J a b hab) n)
    (by simpa only [Category.id_comp] using cohomologyRestriction_ordered J n a b hab)

/-- Ordered kernels retain their common inclusion into total cohomology. -/
@[reassoc (attr := simp)]
theorem cohomologyKernelStep_inclusion (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) :
    cohomologyKernelStep J n a b hab ≫ kernel.ι (cohomologyRestriction J n b) =
      kernel.ι (cohomologyRestriction J n a) := by
  simp only [cohomologyKernelStep, kernel.map, kernel.lift_ι, Category.comp_id]

/-- Exactness comparisons commute with the ordered filtration inclusions. -/
@[reassoc]
theorem cohomologyImageKernelIso_ordered (J : EInt ⥤ CochainComplex C ℤ)
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (n a b : ℤ) (hab : a ≤ b) :
    cohomologyImageStep J n a b hab ≫ (cohomologyImageKernelIso J hJ n b).hom =
      (cohomologyImageKernelIso J hJ n a).hom ≫ cohomologyKernelStep J n a b hab := by
  apply (cancel_mono (kernel.ι (cohomologyRestriction J n b))).1
  simp only [Category.assoc, cohomologyImageKernelIso_inclusion,
    cohomologyImageStep_inclusion, cohomologyKernelStep_inclusion]

/-- A filtered cochain map induces the canonical map of upper quotients. -/
def upperQuotientMap {J J' : EInt ⥤ CochainComplex C ℤ} (η : J ⟶ J') (a : ℤ) :
    upperQuotient J a ⟶ upperQuotient J' a :=
  cokernel.map (J.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
    (J'.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
    (η.app (a : EInt)) (η.app ⊤) (η.naturality _)

/-- The quotient map acts by the original total cochain map on quotient representatives. -/
@[reassoc (attr := simp)]
theorem upperQuotientMap_projection {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (a : ℤ) :
    cokernel.π (J.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))) ≫ upperQuotientMap η a =
      η.app ⊤ ≫ cokernel.π (J'.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))) := by
  simp only [upperQuotientMap, cokernel.map, cokernel.π_desc]

/-- The total cohomology restriction is natural in the original filtered map. -/
@[reassoc]
theorem cohomologyRestriction_naturality {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a : ℤ) :
    cohomologyRestriction J n a ≫ HomologicalComplex.homologyMap (upperQuotientMap η a) n =
      HomologicalComplex.homologyMap (η.app ⊤) n ≫ cohomologyRestriction J' n a := by
  dsimp only [cohomologyRestriction]
  rw [← HomologicalComplex.homologyMap_comp, upperQuotientMap_projection,
    HomologicalComplex.homologyMap_comp]

/-- The coefficient action on restriction kernels is the native kernel map. -/
def cohomologyKernelMap {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a : ℤ) :
    kernel (cohomologyRestriction J n a) ⟶ kernel (cohomologyRestriction J' n a) :=
  kernel.map _ _ (HomologicalComplex.homologyMap (η.app ⊤) n)
    (HomologicalComplex.homologyMap (upperQuotientMap η a) n)
    (cohomologyRestriction_naturality η n a)

/-- The kernel action retains the original total cohomology square. -/
@[reassoc (attr := simp)]
theorem cohomologyKernelMap_inclusion {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a : ℤ) :
    cohomologyKernelMap η n a ≫ kernel.ι (cohomologyRestriction J' n a) =
      kernel.ι (cohomologyRestriction J n a) ≫ HomologicalComplex.homologyMap (η.app ⊤) n :=
  kernel.lift_ι _ _ _

/-- Image and restriction-kernel models commute with the original coefficient maps. -/
@[reassoc]
theorem cohomologyImageKernelIso_naturality {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J')
    (hJ : ∀ {i j : EInt} (f : i ⟶ j), Mono (J.map f))
    (hJ' : ∀ {i j : EInt} (f : i ⟶ j), Mono (J'.map f)) (n a : ℤ) :
    cohomologyImageMap η n a ≫ (cohomologyImageKernelIso J' hJ' n a).hom =
      (cohomologyImageKernelIso J hJ n a).hom ≫ cohomologyKernelMap η n a := by
  apply (cancel_mono (kernel.ι (cohomologyRestriction J' n a))).1
  simp only [Category.assoc, cohomologyImageKernelIso_inclusion,
    cohomologyImageMap_inclusion, cohomologyKernelMap_inclusion,
    cohomologyImageKernelIso_inclusion_assoc]

section Products

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

/-- The earned image product transported to the actual restriction kernels. -/
def cohomologyKernelProduct
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b n m k : ℤ) (hnm : n + m = k) :
    kernel (cohomologyRestriction F n a) ⊗ kernel (cohomologyRestriction G m b) ⟶
      kernel (cohomologyRestriction H k (a + b)) :=
  ((cohomologyImageKernelIso F hF n a).inv ⊗ₘ
      (cohomologyImageKernelIso G hG m b).inv) ≫
    D.cohomologyImageProduct hH a b n m k hnm ≫
      (cohomologyImageKernelIso H hH k (a + b)).hom

/-- Restriction-kernel multiplication is the original total cohomology product under inclusion. -/
@[reassoc]
theorem cohomologyKernelProduct_inclusion
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b n m k : ℤ) (hnm : n + m = k) :
    D.cohomologyKernelProduct hF hG hH a b n m k hnm ≫
        kernel.ι (cohomologyRestriction H k (a + b)) =
      (kernel.ι (cohomologyRestriction F n a) ⊗ₘ
        kernel.ι (cohomologyRestriction G m b)) ≫ D.total.homologyProductAt n m k hnm := by
  simp only [cohomologyKernelProduct, Category.assoc,
    cohomologyImageKernelIso_inclusion, cohomologyImageProduct_inclusion,
    tensorHom_comp_tensorHom_assoc, cohomologyImageKernelIso_inv_inclusion]

end Products
end HomologicalComplex.DGCochainPairing.Filtered
