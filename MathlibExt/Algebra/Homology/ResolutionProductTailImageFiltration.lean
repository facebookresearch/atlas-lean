/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailHomologyFiltration
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Image filtration on the original product-total cohomology

The retained product-tail construction defines each filtration piece as the
image of its actual tail cohomology map into the chosen product total. Here
the ordered image maps form a decreasing diagram with its monic maps to that
same cohomology object. The canonical epimorphisms from tail cohomology retain
the original nested-tail maps.

The graded object is the existing cokernel of consecutive image inclusions.
There is an actual epimorphism to it from the cokernel of the adjacent tail
cohomology map. A general abelian cokernel lemma gives the precise kernel
condition for this particular epimorphism to be an isomorphism. No infinity
page identification, boundedness, or vanishing of a Milnor object is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B A' B' : C}
  (f : A ⟶ B) (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
  (w : f ≫ b = a ≫ f') [Epi a] [Epi b]

/-- Descend the original cokernel projection through an epimorphism when
its actual kernel is killed by that projection. -/
def cokernelMapKernelLift
    (h : kernel.ι b ≫ cokernel.π f = 0) : B' ⟶ cokernel f :=
  epiDesc b (cokernel.π f) h

/-- The descended map retains the original cokernel projection. -/
@[reassoc (attr := simp)]
theorem cokernelMapKernelLift_fac (h : kernel.ι b ≫ cokernel.π f = 0) :
    b ≫ cokernelMapKernelLift f b h = cokernel.π f :=
  comp_epiDesc b (cokernel.π f) h

/-- The commuting epimorphism square makes the descended projection
vanish on the second map. -/
@[reassoc]
theorem cokernelMapKernelLift_zero (h : kernel.ι b ≫ cokernel.π f = 0) :
    f' ≫ cokernelMapKernelLift f b h = 0 := by
  apply (cancel_epi a).1
  rw [← Category.assoc, ← w, Category.assoc, cokernelMapKernelLift_fac,
    cokernel.condition, comp_zero]

/-- A commuting square of epimorphisms induces an actual isomorphism of
cokernels when the kernel of its target map dies in the original cokernel. -/
def cokernelMapIsoOfEpiKernel (h : kernel.ι b ≫ cokernel.π f = 0) :
    cokernel f ≅ cokernel f' where
  hom := cokernel.map f f' a b w
  inv := cokernel.desc f' (cokernelMapKernelLift f b h)
    (cokernelMapKernelLift_zero f f' a b w h)
  hom_inv_id := by
    apply (cancel_epi (cokernel.π f)).1
    simp only [cokernel.map, Category.assoc, cokernel.π_desc_assoc,
      cokernel.π_desc, cokernelMapKernelLift_fac, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π f')).1
    simp only [cokernel.π_desc_assoc, Category.comp_id]
    apply (cancel_epi b).1
    simp only [Category.assoc, cokernelMapKernelLift_fac_assoc,
      cokernel.map, cokernel.π_desc]

/-- The actual cokernel map is invertible exactly when the kernel of the
epimorphism on targets is killed by the original cokernel projection. -/
theorem cokernelMap_isIso_iff_epiKernel :
    IsIso (cokernel.map f f' a b w) ↔ kernel.ι b ≫ cokernel.π f = 0 := by
  constructor
  · intro h
    letI := h
    apply (cancel_mono (cokernel.map f f' a b w)).1
    simp only [Category.assoc, cokernel.map, cokernel.π_desc,
      kernel.condition_assoc, zero_comp]
  · intro h
    change IsIso (cokernelMapIsoOfEpiKernel f f' a b w h).hom
    infer_instance

end CategoryTheory.Abelian

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The actual inclusion between homology-image filtration pieces at any
two ordered resolution cuts. -/
def dualResolutionTailHomologyImageMap (a b n : ℤ) (hab : a ≤ b) :
    (K.dualResolutionTailHomologyImage b n : D) ⟶
      (K.dualResolutionTailHomologyImage a n : D) :=
  Subobject.ofLE _ _ (K.dualResolutionTailHomologyImage_antitone n hab)

instance dualResolutionTailHomologyImageMap_mono (a b n : ℤ) (hab : a ≤ b) :
    Mono (K.dualResolutionTailHomologyImageMap a b n hab) := by
  dsimp only [dualResolutionTailHomologyImageMap]
  infer_instance

/-- Every ordered image map retains its actual map to product-total cohomology. -/
@[reassoc (attr := simp)]
theorem dualResolutionTailHomologyImageMap_toTotal (a b n : ℤ) (hab : a ≤ b) :
    K.dualResolutionTailHomologyImageMap a b n hab ≫
        (K.dualResolutionTailHomologyImage a n).arrow =
      (K.dualResolutionTailHomologyImage b n).arrow :=
  Subobject.ofLE_arrow _

/-- Equal cuts give the identity on the actual homology image. -/
@[simp]
theorem dualResolutionTailHomologyImageMap_refl (a n : ℤ) :
    K.dualResolutionTailHomologyImageMap a a n le_rfl = 𝟙 _ :=
  Subobject.ofLE_refl _

/-- Three nested cuts give the same image inclusion by either factorization. -/
@[reassoc (attr := simp)]
theorem dualResolutionTailHomologyImageMap_comp (a b c n : ℤ)
    (hab : a ≤ b) (hbc : b ≤ c) :
    K.dualResolutionTailHomologyImageMap b c n hbc ≫
        K.dualResolutionTailHomologyImageMap a b n hab =
      K.dualResolutionTailHomologyImageMap a c n (hab.trans hbc) :=
  Subobject.ofLE_comp_ofLE _ _ _ _ _

/-- The ordered image map at consecutive cuts is the existing graded-step map. -/
@[simp]
theorem dualResolutionTailHomologyImageMap_step (p n : ℤ) :
    K.dualResolutionTailHomologyImageMap p (p + 1) n (by omega) =
      K.dualResolutionTailHomologyStep p n := rfl

/-- The physical image pieces form a decreasing diagram indexed by opposite integers. -/
def dualResolutionTailHomologyFiltration (n : ℤ) : ℤᵒᵖ ⥤ D where
  obj i := (K.dualResolutionTailHomologyImage (Opposite.unop i) n : D)
  map {i j} f := K.dualResolutionTailHomologyImageMap
    (Opposite.unop j) (Opposite.unop i) n (leOfHom f.unop)
  map_id i := K.dualResolutionTailHomologyImageMap_refl (Opposite.unop i) n
  map_comp {i j k} f g :=
    (K.dualResolutionTailHomologyImageMap_comp
      (Opposite.unop k) (Opposite.unop j) (Opposite.unop i) n
      (leOfHom g.unop) (leOfHom f.unop)).symm

/-- The image diagram maps naturally to the same actual product-total cohomology object. -/
def dualResolutionTailHomologyFiltrationInclusion (n : ℤ) :
    K.dualResolutionTailHomologyFiltration n ⟶
      (Functor.const ℤᵒᵖ).obj (K.dualResolutionTotal.homology n) where
  app i := (K.dualResolutionTailHomologyImage (Opposite.unop i) n).arrow
  naturality i j f := by
    change K.dualResolutionTailHomologyImageMap
        (Opposite.unop j) (Opposite.unop i) n (leOfHom f.unop) ≫
          (K.dualResolutionTailHomologyImage (Opposite.unop j) n).arrow =
      (K.dualResolutionTailHomologyImage (Opposite.unop i) n).arrow ≫ 𝟙 _
    rw [Category.comp_id]
    exact K.dualResolutionTailHomologyImageMap_toTotal _ _ _ _

/-- The original tail cohomology map factors epimorphically through its actual image. -/
def dualResolutionTailHomologyToImage (p n : ℤ) :
    (K.dualResolutionTail p).homology n ⟶
      (K.dualResolutionTailHomologyImage p n : D) :=
  factorThruImage (HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n) ≫
    (Subobject.underlyingIso
      (image.ι (HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n))).inv

instance dualResolutionTailHomologyToImage_epi (p n : ℤ) :
    Epi (K.dualResolutionTailHomologyToImage p n) := by
  dsimp only [dualResolutionTailHomologyToImage]
  infer_instance

/-- The image factorization retains the original map on product-total cohomology. -/
@[reassoc (attr := simp)]
theorem dualResolutionTailHomologyToImage_toTotal (p n : ℤ) :
    K.dualResolutionTailHomologyToImage p n ≫
        (K.dualResolutionTailHomologyImage p n).arrow =
      HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n := by
  dsimp only [dualResolutionTailHomologyToImage, dualResolutionTailHomologyImage]
  rw [Category.assoc, Subobject.underlyingIso_arrow, image.fac]

/-- Passing to images preserves the original nested-tail cohomology maps. -/
@[reassoc]
theorem dualResolutionTailHomologyToImage_naturality (a b n : ℤ) (hab : a ≤ b) :
    HomologicalComplex.homologyMap (K.dualResolutionTailMap a b hab) n ≫
        K.dualResolutionTailHomologyToImage a n =
      K.dualResolutionTailHomologyToImage b n ≫
        K.dualResolutionTailHomologyImageMap a b n hab := by
  apply (cancel_mono (K.dualResolutionTailHomologyImage a n).arrow).1
  simp only [Category.assoc, dualResolutionTailHomologyToImage_toTotal,
    dualResolutionTailHomologyImageMap_toTotal]
  rw [← HomologicalComplex.homologyMap_comp, dualResolutionTailMap_inclusion]

/-- The consecutive image square retains the actual adjacent tail map. -/
@[reassoc]
theorem dualResolutionTailHomologyToImage_step (p n : ℤ) :
    HomologicalComplex.homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n ≫
        K.dualResolutionTailHomologyToImage p n =
      K.dualResolutionTailHomologyToImage (p + 1) n ≫
        K.dualResolutionTailHomologyStep p n := by
  simpa only [dualResolutionTailHomologyImageMap_step] using
    K.dualResolutionTailHomologyToImage_naturality p (p + 1) n (by omega)

/-- The actual quotient of the image piece is the retained graded object. -/
def dualResolutionTailHomologyToGraded (p n : ℤ) :
    (K.dualResolutionTail p).homology n ⟶ K.dualResolutionTailHomologyGraded p n :=
  K.dualResolutionTailHomologyToImage p n ≫ cokernel.π (K.dualResolutionTailHomologyStep p n)

instance dualResolutionTailHomologyToGraded_epi (p n : ℤ) :
    Epi (K.dualResolutionTailHomologyToGraded p n) := by
  dsimp only [dualResolutionTailHomologyToGraded]
  infer_instance

/-- The lower tail is killed by the actual graded quotient. -/
@[reassoc (attr := simp)]
theorem dualResolutionTailHomologyToGraded_zero (p n : ℤ) :
    HomologicalComplex.homologyMap (K.dualResolutionTailMap p (p + 1) (by omega)) n ≫
        K.dualResolutionTailHomologyToGraded p n = 0 := by
  rw [dualResolutionTailHomologyToGraded, ← Category.assoc,
    dualResolutionTailHomologyToImage_step, Category.assoc, cokernel.condition, comp_zero]

/-- The original adjacent tail cohomology cokernel maps to the actual graded image quotient. -/
def dualResolutionTailHomologyQuotientComparison (p n : ℤ) :
    cokernel (HomologicalComplex.homologyMap
      (K.dualResolutionTailMap p (p + 1) (by omega)) n) ⟶
        K.dualResolutionTailHomologyGraded p n :=
  cokernel.map _ (K.dualResolutionTailHomologyStep p n)
    (K.dualResolutionTailHomologyToImage (p + 1) n)
    (K.dualResolutionTailHomologyToImage p n)
    (K.dualResolutionTailHomologyToImage_step p n)

/-- The comparison retains the actual quotient projection and image factorization. -/
@[reassoc (attr := simp)]
theorem dualResolutionTailHomologyQuotientComparison_π (p n : ℤ) :
    cokernel.π (HomologicalComplex.homologyMap
        (K.dualResolutionTailMap p (p + 1) (by omega)) n) ≫
          K.dualResolutionTailHomologyQuotientComparison p n =
      K.dualResolutionTailHomologyToGraded p n := by
  simp only [dualResolutionTailHomologyQuotientComparison, cokernel.map,
    cokernel.π_desc, dualResolutionTailHomologyToGraded]

instance dualResolutionTailHomologyQuotientComparison_epi (p n : ℤ) :
    Epi (K.dualResolutionTailHomologyQuotientComparison p n) :=
  epi_of_epi_fac (K.dualResolutionTailHomologyQuotientComparison_π p n)

/-- This particular quotient comparison is invertible exactly when the kernel of
the actual tail-to-image epimorphism dies in the adjacent tail cohomology cokernel. -/
theorem dualResolutionTailHomologyQuotientComparison_isIso_iff (p n : ℤ) :
    IsIso (K.dualResolutionTailHomologyQuotientComparison p n) ↔
      kernel.ι (K.dualResolutionTailHomologyToImage p n) ≫
        cokernel.π (HomologicalComplex.homologyMap
          (K.dualResolutionTailMap p (p + 1) (by omega)) n) = 0 :=
  CategoryTheory.Abelian.cokernelMap_isIso_iff_epiKernel _ _ _ _
    (K.dualResolutionTailHomologyToImage_step p n)

end HomologicalComplex₂
