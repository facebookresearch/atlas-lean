/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Abelian.Basic
public import MathlibExt.Algebra.Homology.HomComplexKernelBaseChange

/-!
# Epic kernel comparisons for right exact coefficient change

If a coefficient morphism is epic and a functor preserves the cokernel of
its native kernel inclusion, the original kernel comparison is epic. Its
own native kernel therefore measures the remaining failure of kernel
preservation. The comparison and its short exact sequence are the existing
native maps; no flatness or desired comparison isomorphism is assumed.

Native scalar extension supplies the required colimit preservation. This
applies to nonflat coefficient rings as well as flat ones.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [Epi f]
  [PreservesColimit (parallelPair (kernel.ι f) 0) F]

/-- Right exactness at the actual kernel inclusion earns an epic comparison. -/
theorem kernelComparison_epi_of_preservesCokernel : Epi (kernelComparison f F) := by
  have hS := ShortComplex.kernelSequence_exact f
  have hMap : ((ShortComplex.kernelSequence f).map F).Exact :=
    hS.map_of_epi_of_preservesCokernel F (by infer_instance) (by infer_instance)
  simpa only [ShortComplex.kernelSequence, ShortComplex.map_f, ShortComplex.map_g,
    kernelComparison] using hMap.epi_kernelLift

/-- The same comparison has its canonical kernel short exact sequence. -/
theorem kernelComparison_kernelSequence_shortExact :
    (ShortComplex.kernelSequence (kernelComparison f F)).ShortExact := by
  letI := kernelComparison_epi_of_preservesCokernel F f
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _)
    (by infer_instance) (by infer_instance)

/-- The remaining kernel obstruction vanishes exactly when the original kernel is preserved. -/
theorem preservesKernel_iff_isZero_kernelComparison_kernel :
    PreservesLimit (parallelPair f 0) F ↔ IsZero (kernel (kernelComparison f F)) := by
  constructor
  · intro h
    letI := h
    exact isZero_kernel_of_mono (kernelComparison f F)
  · intro h
    letI := kernelComparison_epi_of_preservesCokernel F f
    haveI : Mono (kernelComparison f F) :=
      Abelian.mono_of_kernel_ι_eq_zero _ (h.eq_of_src _ _)
    haveI : IsIso (kernelComparison f F) := isIso_of_mono_of_epi _
    exact PreservesKernel.of_iso_comparison F f

end CategoryTheory

namespace ModuleCat

universe uR uS uM

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
  (σ : R →+* S)
  {M N : ModuleCat.{max uM uS} R} (f : M ⟶ N) [Epi f]

attribute [local instance] CochainComplex.HomComplex.Cochain.extendScalars_additive

/-- Any coefficient-ring map gives an epic comparison for an epic module map. -/
theorem extendScalars_kernelComparison_epi :
    Epi (kernelComparison f (extendScalars.{uR, uS, max uM uS} σ)) :=
  CategoryTheory.kernelComparison_epi_of_preservesCokernel _ f

/-- The original nonflat scalar comparison, with its canonical obstruction kernel. -/
theorem extendScalars_kernelComparison_shortExact :
    (ShortComplex.kernelSequence
      (kernelComparison f (extendScalars.{uR, uS, max uM uS} σ))).ShortExact :=
  CategoryTheory.kernelComparison_kernelSequence_shortExact _ f

/-- No flatness is needed to characterize preservation by the actual comparison kernel. -/
theorem extendScalars_preservesKernel_iff_isZero_comparisonKernel :
    PreservesLimit (parallelPair f 0) (extendScalars.{uR, uS, max uM uS} σ) ↔
      IsZero (kernel (kernelComparison f (extendScalars.{uR, uS, max uM uS} σ))) :=
  CategoryTheory.preservesKernel_iff_isZero_kernelComparison_kernel _ f

end ModuleCat
