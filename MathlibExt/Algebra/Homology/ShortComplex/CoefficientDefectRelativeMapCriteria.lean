/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectOneSidedTransfer

/-!
# Actual relative kernel-cokernel obstructions to coefficient defect isomorphisms

For abelian C,D and zero-preserving F,G:C⥤D, use an actual coefficient
transformation τ:F⟶G and an exact short complex S. At S.f=0, a monic
middle component makes the actual mapped-arrow kernel map monic. The
incoming-defect map is invertible precisely when that native kernel map
has zero cokernel. At S.g=0, an epic middle component makes the native
cokernel map epic, and the outgoing-defect map is invertible precisely
when that map has zero kernel.

The obstructions are actual native objects of the original coefficient
square. No expected comparison, full functor, image projectivity or
global coefficient exactness is used.

Source: actual defect-map tests and native abelian kernel/cokernel criteria.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **A monic middle component reduces incoming invertibility to its actual relative cokernel.**

For C,D,F,G,τ,S with actual S.Exact,S.f=0 and Mono(τ.app S.X₂), let
kτ=kernel.map(F(S.g),G(S.g),τ₂,τ₃,τ.naturality S.g). Then
\[
 \operatorname{IsIso}(D_L(S,\tau))\iff\operatorname{IsZero}(\operatorname{coker}k_\tau).
\]
The native kernel map is proved monic from the original middle component.

Source: incomingCoefficientDefectMap_native_tests and native epi_of_cokernel_π_eq_zero. -/
lemma incomingCoefficientDefectMap_isIso_iff_relative_cokernel_isZero
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) [Mono (τ.app S.X₂)] :
    let k := kernel.map (F.map S.g) (G.map S.g)
      (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
    IsIso (incomingCoefficientDefectMap S τ) ↔ IsZero (cokernel k) := by
  let k := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  letI : Mono k := (incomingCoefficientDefectMap_native_tests S τ hS hf).2.1.mp
    (incomingCoefficientDefectMap_mono_of_component S τ hS hf)
  constructor
  · intro hm
    letI : IsIso k := (incomingCoefficientDefectMap_native_tests S τ hS hf).2.2.2.mp hm
    exact isZero_cokernel_of_epi k
  · intro hz
    letI : Epi k := Abelian.epi_of_cokernel_π_eq_zero k (hz.eq_of_tgt _ _)
    exact (incomingCoefficientDefectMap_native_tests S τ hS hf).2.2.2.mpr inferInstance

/-- **An epic middle component reduces outgoing invertibility to its actual relative kernel.**

For the same categories and coefficients with actual S.Exact,S.g=0 and
Epi(τ.app S.X₂), let qτ be the native cokernel.map on S.f. Then
\[
 \operatorname{IsIso}(D_R(S,\tau))\iff\operatorname{IsZero}(\ker q_\tau).
\]
The native cokernel map is proved epic from the original middle component.

Source: outgoingCoefficientDefectMap_native_tests and native mono_of_kernel_ι_eq_zero. -/
lemma outgoingCoefficientDefectMap_isIso_iff_relative_kernel_isZero
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) [Epi (τ.app S.X₂)] :
    let q := cokernel.map (F.map S.f) (G.map S.f)
      (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
    IsIso (outgoingCoefficientDefectMap S τ) ↔ IsZero (kernel q) := by
  let q := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  letI : Epi q := (outgoingCoefficientDefectMap_native_tests S τ hS hg).2.2.1.mp
    (outgoingCoefficientDefectMap_epi_of_component S τ hS hg)
  constructor
  · intro hm
    letI : IsIso q := (outgoingCoefficientDefectMap_native_tests S τ hS hg).2.2.2.mp hm
    exact isZero_kernel_of_mono q
  · intro hz
    letI : Mono q := Abelian.mono_of_kernel_ι_eq_zero q (hz.eq_of_src _ _)
    exact (outgoingCoefficientDefectMap_native_tests S τ hS hg).2.2.2.mpr inferInstance

end CategoryTheory.ShortComplex
