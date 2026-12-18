/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectMorphismTests
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientArrowKernelCokernelMaps

/-!
# Weaker native four-lemma component tests for actual coefficient defect maps

Let C,D be abelian with independent universes, F,G:C⥤D preserve zero
morphisms, τ:F⟶G and S:ShortComplex C be actually exact. For S.f=0,
an epic middle component and a monic right component make the actual
incoming-defect map epic. For S.g=0, an epic left component and a monic
middle component make the outgoing-defect map monic.

The proof uses the existing native kernelSequence/cokernelSequence and
the actual native short-complex four lemmas. No invertibility of the
middle component, functor exactness or target-projectivity is assumed.
The actual comparison maps retain their original coefficient square.

Source: native ShortComplex four lemmas and actual defect object morphism tests.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **An epic middle and monic right component make the incoming defect map epic.**

For C,D,F,G,τ and actual S.Exact with S.f=0, assume Epi(τ.app S.X₂)
and Mono(τ.app S.X₃). Then the actual incoming-defect map satisfies
\[
 \operatorname{Epi}(D_L(S,\tau)).
\]
The native kernel.map is the first component of the actual kernel-sequence morphism.

Source: native epi_of_mono_of_epi_of_mono and incomingCoefficientDefectMap_native_tests. -/
lemma incomingCoefficientDefectMap_epi_of_middle_epi_right_mono
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0)
    [Epi (τ.app S.X₂)] [Mono (τ.app S.X₃)] :
    Epi (incomingCoefficientDefectMap S τ) := by
  let k := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  letI : Epi k := coefficientKernelMap_epi_of_middle_epi_right_mono S τ
  exact (incomingCoefficientDefectMap_native_tests S τ hS hf).2.2.1.mpr inferInstance

/-- **An epic left and monic middle component make the outgoing defect map monic.**

For the same categories and coefficients, assume actual S.Exact,S.g=0,
Epi(τ.app S.X₁) and Mono(τ.app S.X₂). Then
\[
 \operatorname{Mono}(D_R(S,\tau)).
\]
The native cokernel.map is the third component of the actual cokernel-sequence morphism.

Source: native mono_of_epi_of_epi_of_mono and outgoingCoefficientDefectMap_native_tests. -/
lemma outgoingCoefficientDefectMap_mono_of_left_epi_middle_mono
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0)
    [Epi (τ.app S.X₁)] [Mono (τ.app S.X₂)] :
    Mono (outgoingCoefficientDefectMap S τ) := by
  let q := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  letI : Mono q := coefficientCokernelMap_mono_of_left_epi_middle_mono S τ
  exact (outgoingCoefficientDefectMap_native_tests S τ hS hg).2.1.mpr inferInstance

end CategoryTheory.ShortComplex
