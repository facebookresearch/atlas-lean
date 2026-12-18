/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OriginalMonoKernelComparisonCriterion
public import MathlibExt.CategoryTheory.Limits.OriginalEpiCokernelComparisonCriterion
public import Mathlib.CategoryTheory.EpiMono

/-!
# Native comparison isomorphisms for actual original split arrows

A zero-preserving coefficient functor maps actual split monomorphisms and split
epimorphisms to split maps, without exactness or flatness. The native original
comparison criteria therefore earn kernel-comparison Iso for every split mono
and cokernel-comparison Iso for every split epi. These are specific original
arrows, not blanket kernel/cokernel preservation or expected comparison outcomes.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y)

/-- **An actual original split mono has an invertible native coefficient kernel comparison.**
For original f with an actual retraction, native SplitMono.map gives a
retraction of F(f), so F(f) is mono. The exact original-mono comparison
criterion earns IsIso κker without requiring F exact, flat, faithful or preserving
unrelated original kernels. The actual original kernel objects are retained.

Source: derived here.
-/
theorem kernelComparison_isIso_of_original_splitMono [HasKernel f] (s : SplitMono f) :
    IsIso (kernelComparison f F) := by
  letI : IsSplitMono f := IsSplitMono.mk' s
  letI : IsSplitMono (F.map f) := IsSplitMono.mk' (s.map F)
  exact isIso_kernelComparison_of_original_mono F f

/-- **An actual original split epi has an invertible native coefficient cokernel comparison.**
For f with an actual section, native SplitEpi.map makes F(f) split epi.
The exact original-epi criterion therefore gives IsIso κcoker, preserving its
native opposite direction and actual objects without blanket target quotient
preservation or expected comparison-isomorphism outcome hypotheses.

Source: derived here.
-/
theorem cokernelComparison_isIso_of_original_splitEpi [HasCokernel f] (s : SplitEpi f) :
    IsIso (cokernelComparison f F) := by
  letI : IsSplitEpi f := IsSplitEpi.mk' s
  letI : IsSplitEpi (F.map f) := IsSplitEpi.mk' (s.map F)
  exact isIso_cokernelComparison_of_original_epi F f

end CategoryTheory.Limits
