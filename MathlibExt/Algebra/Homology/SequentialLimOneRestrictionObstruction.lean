/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.UnderCokernelImage
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Sequential lim¹ restriction obstructions to quotient comparisons

Let `η : F ⟶ G` be a morphism of inverse towers. A short exact sequence
`U ⟶ V ⟶ kernel (sequentialLimOneMap η)` identifies the obstruction to
the canonical boundary-quotient comparison
`cokernel a ⟶ cokernel (a ≫ u)` for any boundary map `a : B ⟶ U`.

The criterion retains the kernel of the given restriction map; it does not
assert that this kernel vanishes. For towers of integer cochain complexes,
the degree-`N` criterion uses the restriction on `H^N` itself.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits.SequentialLimOneRestriction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  {F G : ℕᵒᵖ ⥤ C} (η : F ⟶ G) {B U V W : C}
  (a : B ⟶ U) (u : U ⟶ V) (v : V ⟶ kernel (sequentialLimOneMap η))
  (w : u ≫ v = 0) (hS : (ShortComplex.mk u v w).ShortExact)

include hS

/-- The obstruction chart is constructed from the original epimorphism
to the restriction kernel and its cokernel universal property. -/
def cokernelKernelIso : cokernel u ≅ kernel (sequentialLimOneMap η) :=
  (cokernelIsCokernel u).coconePointUniqueUpToIso hS.gIsCokernel

@[reassoc]
theorem cokernelKernelIso_π :
    cokernel.π u ≫ (cokernelKernelIso η u v w hS).hom = v :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- The canonical fixed-source quotient comparison is invertible exactly
when the kernel of the given lim¹ restriction map is zero. -/
theorem quotient_isIso_iff_kernel_isZero :
    IsIso ((underCokernel B).map
      (show Under.mk a ⟶ Under.mk (a ≫ u) from Under.homMk u rfl)) ↔
        IsZero (kernel (sequentialLimOneMap η)) := by
  letI : Mono u := hS.mono_f
  exact (underCokernel_isIso_iff_isZero a u).trans
    (cokernelKernelIso η u v w hS).isZero_iff

/-- After a monic realization map, image equality for the canonical
quotient comparison is equivalent to zero obstruction. -/
theorem quotient_image_eq_iff_kernel_isZero
    (r : cokernel (a ≫ u) ⟶ W) [Mono r] :
    imageSubobject ((underCokernel B).map
      (show Under.mk a ⟶ Under.mk (a ≫ u) from Under.homMk u rfl) ≫ r) =
        imageSubobject r ↔ IsZero (kernel (sequentialLimOneMap η)) := by
  letI : Mono u := hS.mono_f
  exact (underCokernel_image_eq_iff_isZero a u r).trans
    (cokernelKernelIso η u v w hS).isZero_iff

end CategoryTheory.Limits.SequentialLimOneRestriction

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  {F G : ℕᵒᵖ ⥤ CochainComplex C ℤ} (η : F ⟶ G) (N : ℤ)
  {B U V W : C} (a : B ⟶ U) (u : U ⟶ V)
  (v : V ⟶ kernel (sequentialLimOneMap
    (Functor.whiskerRight η (homologyFunctor C (.up ℤ) N))))
  (w : u ≫ v = 0) (hS : (ShortComplex.mk u v w).ShortExact)

include hS

/-- The degree-`N` image criterion uses the actual lim¹ restriction on
the degree-`N` homology towers, with no shift to `N-1`. -/
theorem cohomology_limOne_quotient_image_eq_iff_kernel_isZero
    (r : cokernel (a ≫ u) ⟶ W) [Mono r] :
    imageSubobject ((underCokernel B).map
      (show Under.mk a ⟶ Under.mk (a ≫ u) from Under.homMk u rfl) ≫ r) =
        imageSubobject r ↔ IsZero (kernel (sequentialLimOneMap
          (Functor.whiskerRight η (homologyFunctor C (.up ℤ) N)))) :=
  CategoryTheory.Limits.SequentialLimOneRestriction.quotient_image_eq_iff_kernel_isZero
    (Functor.whiskerRight η (homologyFunctor C (.up ℤ) N)) a u v w hS r

end HomologicalComplex
