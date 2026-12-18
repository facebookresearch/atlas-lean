/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectMaps
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomology

/-!
# Actual local coefficient tests for one-zero defect isomorphisms

Let C,D be abelian, F,G : C ⥤ D preserve zero morphisms, τ : F ⟶ G and
S : ShortComplex C be actually exact. For an incoming-zero source, an
invertible middle coefficient component and monic right component make the
native mapped-arrow kernel map an isomorphism. The original kernel object
is zero, so the other comparison-square component is automatically an isomorphism.
The actual incoming-defect coefficient map is therefore an isomorphism.

The outgoing-zero dual uses an epic left coefficient component and invertible
middle component. These are local conditions at the original S objects,
not invertibility of τ as a natural transformation or exactness of F,G.

Source: native kernel/cokernel map instances and actual zero comparison objects.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Local middle-isomorphism/right-monomorphism coefficients give the actual incoming-defect
isomorphism.**

For C,D,F,G,τ,S with actual S.Exact and S.f=0, assume τ at S.X₂ is an
isomorphism and τ at S.X₃ is monic. Then
\[
 \mathrm{IsIso}(D_L(\tau)).
\]
The component at the original zero kernel is automatically an isomorphism.

Source: native kernel.map/cokernel.map isomorphism instances and original exactness. -/
lemma incomingCoefficientDefectMap_isIso_of_local
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) [IsIso (τ.app S.X₂)] [Mono (τ.app S.X₃)] :
    IsIso (incomingCoefficientDefectMap S τ) := by
  letI : Mono S.g := (S.exact_iff_mono hf).mp hS
  letI : IsIso (τ.app (kernel S.g)) := IsZero.isIso
    (Functor.map_isZero F (isZero_kernel_of_mono S.g))
    (Functor.map_isZero G (isZero_kernel_of_mono S.g)) _
  letI : IsIso (kernel.map (F.map S.g) (G.map S.g)
      (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)) := inferInstance
  unfold incomingCoefficientDefectMap
  infer_instance

/-- **Local left-epimorphism/middle-isomorphism coefficients give the actual outgoing-defect
isomorphism.**

For the same abelian categories and coefficients, with actual S.Exact and S.g=0,
assume τ at S.X₁ is epic and τ at S.X₂ is an isomorphism. Then
\[
 \mathrm{IsIso}(D_R(\tau)).
\]
The component at the original zero cokernel is automatically an isomorphism.

Source: native cokernel.map/kernel.map isomorphism instances and original exactness. -/
lemma outgoingCoefficientDefectMap_isIso_of_local
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) [Epi (τ.app S.X₁)] [IsIso (τ.app S.X₂)] :
    IsIso (outgoingCoefficientDefectMap S τ) := by
  letI : Epi S.f := (S.exact_iff_epi hg).mp hS
  letI : IsIso (τ.app (cokernel S.f)) := IsZero.isIso
    (Functor.map_isZero F (isZero_cokernel_of_epi S.f))
    (Functor.map_isZero G (isZero_cokernel_of_epi S.f)) _
  letI : IsIso (cokernel.map (F.map S.f) (G.map S.f)
      (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)) := inferInstance
  unfold outgoingCoefficientDefectMap
  infer_instance

/-- **The incoming local coefficient conditions reflect actual mapped exactness across the two
functors.**

For actual incoming-zero exact S and the local τ conditions above,
\[
 (S\mathrm{map}F).\mathrm{Exact}\iff(S\mathrm{map}G).\mathrm{Exact}.
\]
The actual defect map is an isomorphism; no global exactness of F,G is assumed.

Source: actual incoming-defect isomorphism and defect-homology exactness criteria. -/
lemma map_exact_iff_of_incoming_local_coefficient
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) [IsIso (τ.app S.X₂)] [Mono (τ.app S.X₃)] :
    (S.map F).Exact ↔ (S.map G).Exact := by
  letI := incomingCoefficientDefectMap_isIso_of_local S τ hS hf
  rw [map_exact_iff_incomingCoefficientDefect_isZero S F hS hf,
    map_exact_iff_incomingCoefficientDefect_isZero S G hS hf]
  constructor
  · intro h
    exact IsZero.of_iso h (asIso (incomingCoefficientDefectMap S τ)).symm
  · intro h
    exact IsZero.of_iso h (asIso (incomingCoefficientDefectMap S τ))

/-- **The outgoing local coefficient conditions reflect actual mapped exactness across the two
functors.**

For actual outgoing-zero exact S and the local τ conditions above,
\[
 (S\mathrm{map}F).\mathrm{Exact}\iff(S\mathrm{map}G).\mathrm{Exact}.
\]
The native defect isomorphism supplies both directions without global functor exactness.

Source: actual outgoing-defect isomorphism and defect-homology exactness criteria. -/
lemma map_exact_iff_of_outgoing_local_coefficient
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) [Epi (τ.app S.X₁)] [IsIso (τ.app S.X₂)] :
    (S.map F).Exact ↔ (S.map G).Exact := by
  letI := outgoingCoefficientDefectMap_isIso_of_local S τ hS hg
  rw [map_exact_iff_outgoingCoefficientDefect_isZero S F hS hg,
    map_exact_iff_outgoingCoefficientDefect_isZero S G hS hg]
  constructor
  · intro h
    exact IsZero.of_iso h (asIso (outgoingCoefficientDefectMap S τ)).symm
  · intro h
    exact IsZero.of_iso h (asIso (outgoingCoefficientDefectMap S τ))

end CategoryTheory.ShortComplex

