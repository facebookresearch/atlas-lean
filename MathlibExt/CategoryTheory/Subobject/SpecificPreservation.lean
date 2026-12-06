/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.FamilyMap
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Specific kernel and cokernel preservation for subobject comparisons

Preserving the kernel of one monomorphism or the cokernel of one epimorphism
suffices to earn its mapped property. The actual preserved-kernel inclusion
identifies mapped kernel subobjects. No reflection or faithfulness is used.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

lemma mapped_mono_of_preserved_kernel {X Y : C} (f : X ⟶ Y) [Mono f]
    [PreservesLimit (parallelPair f 0) F] : Mono (F.map f) := by
  apply Abelian.mono_of_kernel_ι_eq_zero (F.map f)
  rw [← PreservesKernel.iso_inv_ι F f, kernel.ι_of_mono f, F.map_zero, comp_zero]

lemma mapped_epi_of_preserved_cokernel {X Y : C} (f : X ⟶ Y) [Epi f]
    [PreservesColimit (parallelPair f 0) F] : Epi (F.map f) := by
  apply Abelian.epi_of_cokernel_π_eq_zero (F.map f)
  rw [← PreservesCokernel.π_iso_hom F f, cokernel.π_of_epi f, F.map_zero, zero_comp]

/-- Map a particular subobject after earning its mapped inclusion is mono. -/
def mappedSubobject {X : C} (U : Subobject X)
    [PreservesLimit (parallelPair U.arrow 0) F] : Subobject (F.obj X) := by
  letI : Mono (F.map U.arrow) := mapped_mono_of_preserved_kernel F U.arrow
  exact Subobject.mk (F.map U.arrow)

/-- The chart is the native underlyingIso of the actual mapped inclusion. -/
def mappedSubobjectIso {X : C} (U : Subobject X)
    [PreservesLimit (parallelPair U.arrow 0) F] :
    F.obj (U : C) ≅ (mappedSubobject F U : D) := by
  letI : Mono (F.map U.arrow) := mapped_mono_of_preserved_kernel F U.arrow
  exact (Subobject.underlyingIso (F.map U.arrow)).symm

@[reassoc]
lemma mappedSubobjectIso_arrow {X : C} (U : Subobject X)
    [PreservesLimit (parallelPair U.arrow 0) F] :
    (mappedSubobjectIso F U).hom ≫ (mappedSubobject F U).arrow = F.map U.arrow := by
  exact Subobject.underlyingIso_arrow _

lemma mappedSubobject_le {X : C} (U V : Subobject X) (h : U ≤ V)
    [PreservesLimit (parallelPair U.arrow 0) F]
    [PreservesLimit (parallelPair V.arrow 0) F] : mappedSubobject F U ≤ mappedSubobject F V := by
  letI : Mono (F.map U.arrow) := mapped_mono_of_preserved_kernel F U.arrow
  letI : Mono (F.map V.arrow) := mapped_mono_of_preserved_kernel F V.arrow
  exact Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE U V h)) (by
    rw [← F.map_comp, Subobject.ofLE_arrow])

/-- Map the chosen kernel subobject through its native kernel-object chart. -/
def mappedKernelIso {X Y : C} (q : X ⟶ Y)
    [PreservesLimit (parallelPair q 0) F] :
    F.obj (kernelSubobject q : C) ≅ kernel (F.map q) :=
  F.mapIso (kernelSubobjectIso q) ≪≫ PreservesKernel.iso F q

@[reassoc]
lemma mappedKernelIso_ι {X Y : C} (q : X ⟶ Y)
    [PreservesLimit (parallelPair q 0) F] :
    (mappedKernelIso F q).hom ≫ kernel.ι (F.map q) = F.map (kernelSubobject q).arrow := by
  rw [mappedKernelIso, Iso.trans_hom, Category.assoc, PreservesKernel.iso_hom,
    kernelComparison_comp_ι, ← F.map_comp, kernelSubobject_arrow]

/-- The actual mapped kernel inclusion represents the native target kernel subobject. -/
lemma mappedKernelSubobject_eq {X Y : C} (q : X ⟶ Y)
    [PreservesLimit (parallelPair q 0) F] :
    letI : Mono (F.map (kernelSubobject q).arrow) := by
      rw [← mappedKernelIso_ι F q]
      infer_instance
    Subobject.mk (F.map (kernelSubobject q).arrow) = kernelSubobject (F.map q) := by
  dsimp only
  exact Subobject.mk_eq_mk_of_comm _ _ (mappedKernelIso F q) (mappedKernelIso_ι F q)

/-- A preserved cokernel chart always retains the actual mapped projection. -/
@[reassoc]
lemma mapped_cokernel_projection {X Y : C} (f : X ⟶ Y)
    [PreservesColimit (parallelPair f 0) F] :
    F.map (cokernel.π f) ≫ (PreservesCokernel.iso F f).hom = cokernel.π (F.map f) :=
  PreservesCokernel.π_iso_hom F f

end CategoryTheory.Functor
