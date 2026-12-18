/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# The actual kernel or cokernel defect of one-zero coefficient exactness

Let C,D be abelian with independent object and morphism universes, F : C ⥤ D
preserve zero morphisms and S : ShortComplex C be actually exact. If S.f=0,
mapped exactness is equivalent to preservation of the actual kernel of S.g.
If S.g=0, mapped exactness is equivalent to preservation of the actual cokernel
of S.f. These are the original primitive diagrams, not global exactness premises.

The actual kernel/cokernel comparison isomorphism detects the same defect.
Left exact coefficients suffice in the incoming-zero case, while right exact
coefficients suffice in the outgoing-zero case. No cochain-homology comparison,
product construction or supplied expected isomorphism is introduced.

Source: native ShortComplex exactness, primitive kernel/cokernel comparison interfaces.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **An exact incoming-zero short complex maps to an exact complex exactly at its actual kernel
diagram.**

For C,D,F,S as above with S.Exact and S.f=0,
\[
 (S.\mathrm{map}\,F).\mathrm{Exact}\iff
 F\text{ preserves }\ker(S.g).
\]
The preserved diagram is precisely parallelPair(S.g,0), not a global limit assumption.

Source: exact_iff_mono and native PreservesKernel.of_iso_comparison. -/
lemma map_exact_iff_preservesKernel_of_f_zero
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    (S.map F).Exact ↔ PreservesLimit (parallelPair S.g 0) F := by
  letI : Mono S.g := (S.exact_iff_mono hf).mp hS
  have hfF : (S.map F).f = 0 := by change F.map S.f = 0; rw [hf, F.map_zero]
  have hK : IsZero (F.obj (kernel S.g)) :=
    Functor.map_isZero F (isZero_kernel_of_mono S.g)
  constructor
  · intro h
    letI : Mono (F.map S.g) := ((S.map F).exact_iff_mono hfF).mp h
    letI : IsIso (kernelComparison S.g F) :=
      IsZero.isIso hK (isZero_kernel_of_mono (F.map S.g)) _
    exact PreservesKernel.of_iso_comparison (G := F) (f := S.g)
  · intro h
    letI : PreservesLimit (parallelPair S.g 0) F := h
    have hKF : IsZero (kernel (F.map S.g)) :=
      IsZero.of_iso hK (PreservesKernel.iso F S.g).symm
    letI : Mono (F.map S.g) :=
      Abelian.mono_of_kernel_ι_eq_zero (f := F.map S.g) (hKF.eq_of_src _ _)
    exact ((S.map F).exact_iff_mono hfF).mpr inferInstance

/-- **An exact outgoing-zero short complex maps to an exact complex exactly at its actual cokernel
diagram.**

For the same abelian categories, zero-preserving F and actually exact S with S.g=0,
\[
 (S.\mathrm{map}\,F).\mathrm{Exact}\iff
 F\text{ preserves }\operatorname{coker}(S.f).
\]
The original parallelPair(S.f,0) colimit is the required primitive diagram.

Source: exact_iff_epi and native PreservesCokernel.of_iso_comparison. -/
lemma map_exact_iff_preservesCokernel_of_g_zero
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    (S.map F).Exact ↔ PreservesColimit (parallelPair S.f 0) F := by
  letI : Epi S.f := (S.exact_iff_epi hg).mp hS
  have hgF : (S.map F).g = 0 := by change F.map S.g = 0; rw [hg, F.map_zero]
  have hQ : IsZero (F.obj (cokernel S.f)) :=
    Functor.map_isZero F (isZero_cokernel_of_epi S.f)
  constructor
  · intro h
    letI : Epi (F.map S.f) := ((S.map F).exact_iff_epi hgF).mp h
    letI : IsIso (cokernelComparison S.f F) :=
      IsZero.isIso (isZero_cokernel_of_epi (F.map S.f)) hQ _
    exact PreservesCokernel.of_iso_comparison (G := F) (f := S.f)
  · intro h
    letI : PreservesColimit (parallelPair S.f 0) F := h
    have hQF : IsZero (cokernel (F.map S.f)) :=
      IsZero.of_iso hQ (PreservesCokernel.iso F S.f).symm
    letI : Epi (F.map S.f) :=
      Abelian.epi_of_cokernel_π_eq_zero (f := F.map S.f) (hQF.eq_of_tgt _ _)
    exact ((S.map F).exact_iff_epi hgF).mpr inferInstance

/-- **The actual incoming-zero exactness defect is measured by the native kernel comparison.**

For C,D,F,S with actual S.Exact and S.f=0,
\[
 (S.\mathrm{map}\,F).\mathrm{Exact}\iff
 \mathrm{IsIso}(\operatorname{kernelComparison}(S.g,F)).
\]
The native comparison is not assumed invertible as a model input.

Source: the actual kernel diagram criterion and native comparison isomorphism interfaces. -/
lemma map_exact_iff_kernelComparison_isIso_of_f_zero
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    (S.map F).Exact ↔ IsIso (kernelComparison S.g F) := by
  constructor
  · intro h
    letI : PreservesLimit (parallelPair S.g 0) F :=
      (map_exact_iff_preservesKernel_of_f_zero S F hS hf).mp h
    infer_instance
  · intro h
    letI : IsIso (kernelComparison S.g F) := h
    exact (map_exact_iff_preservesKernel_of_f_zero S F hS hf).mpr
      (PreservesKernel.of_iso_comparison (G := F) (f := S.g))

/-- **The actual outgoing-zero exactness defect is measured by the native cokernel comparison.**

For C,D,F,S with actual S.Exact and S.g=0,
\[
 (S.\mathrm{map}\,F).\mathrm{Exact}\iff
 \mathrm{IsIso}(\operatorname{cokernelComparison}(S.f,F)).
\]
The comparison direction remains coker(F.map S.f)→F(coker S.f).

Source: the actual cokernel diagram criterion and native comparison isomorphism interfaces. -/
lemma map_exact_iff_cokernelComparison_isIso_of_g_zero
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    (S.map F).Exact ↔ IsIso (cokernelComparison S.f F) := by
  constructor
  · intro h
    letI : PreservesColimit (parallelPair S.f 0) F :=
      (map_exact_iff_preservesCokernel_of_g_zero S F hS hg).mp h
    infer_instance
  · intro h
    letI : IsIso (cokernelComparison S.f F) := h
    exact (map_exact_iff_preservesCokernel_of_g_zero S F hS hg).mpr
      (PreservesCokernel.of_iso_comparison (G := F) (f := S.f))

/-- **Left exact coefficients preserve actual exactness for incoming-zero short complexes.**

For C,D,F,S with zero-preserving F preserving finite limits, S.Exact and S.f=0,
\[
 (S.\mathrm{map}\,F).\mathrm{Exact}.
\]
Only the native kernel diagram is required; no colimit preservation is used.

Source: map_exact_iff_preservesKernel_of_f_zero and finite-limit preservation. -/
lemma map_exact_of_f_zero_preservesFiniteLimits
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] (hS : S.Exact) (hf : S.f = 0) : (S.map F).Exact :=
  (map_exact_iff_preservesKernel_of_f_zero S F hS hf).mpr inferInstance

/-- **Right exact coefficients preserve actual exactness for outgoing-zero short complexes.**

For the same abelian categories, F preserving zero morphisms and finite colimits,
actual S.Exact and S.g=0 give
\[
 (S.\mathrm{map}\,F).\mathrm{Exact}.
\]
Only the native cokernel diagram is required; no limit preservation is used.

Source: map_exact_iff_preservesCokernel_of_g_zero and finite-colimit preservation. -/
lemma map_exact_of_g_zero_preservesFiniteColimits
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteColimits F] (hS : S.Exact) (hg : S.g = 0) : (S.map F).Exact :=
  (map_exact_iff_preservesCokernel_of_g_zero S F hS hg).mpr inferInstance

end CategoryTheory.ShortComplex

