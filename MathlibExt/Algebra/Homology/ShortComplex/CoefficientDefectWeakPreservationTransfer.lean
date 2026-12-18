/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectWeakFourLemmaMaps
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomology
public import MathlibExt.Algebra.Homology.ShortComplex.OneZeroCoefficientExactness

/-!
# Actual one-zero exactness transfer under weaker opposing component conditions

For abelian C,D, zero-preserving F,G:C⥤D and τ:F⟶G, retain an actual
exact source S. If S.f=0, Epi(τ.app S.X₂) and Mono(τ.app S.X₃) transport
mapped exactness from S.map F to S.map G. If S.g=0, Epi(τ.app S.X₁) and
Mono(τ.app S.X₂) reflect mapped exactness from S.map G to S.map F.

These are actual zero-defect consequences of the earned native four-lemma
maps. They also transport the primitive kernel/cokernel preservation of
the original source arrows, without full coefficient exactness or a
supplied isomorphism of coefficient homology objects.

Source: actual defect homology tests and the native four-lemma coefficient maps.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Opposing epic-monic components preserve actual incoming-zero mapped exactness.**

For C,D,F,G,τ,S with actual S.Exact,S.f=0, Epi(τ.app S.X₂)
and Mono(τ.app S.X₃),
\[
 (S\mathrm{map}F).\mathrm{Exact}\Longrightarrow(S\mathrm{map}G).\mathrm{Exact}.
\]
The source zero incoming defect descends through the earned epic defect map.

Source: incomingCoefficientDefectMap_epi_of_middle_epi_right_mono and actual defect exactness. -/
lemma map_exact_preserved_by_incoming_middle_epi_right_mono
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0)
    [Epi (τ.app S.X₂)] [Mono (τ.app S.X₃)] (hF : (S.map F).Exact) :
    (S.map G).Exact := by
  letI := incomingCoefficientDefectMap_epi_of_middle_epi_right_mono S τ hS hf
  have hz := (map_exact_iff_incomingCoefficientDefect_isZero S F hS hf).mp hF
  apply (map_exact_iff_incomingCoefficientDefect_isZero S G hS hf).mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (incomingCoefficientDefectMap S τ)).1
  rw [Category.comp_id, CategoryTheory.Limits.comp_zero]
  exact hz.eq_of_src _ _

/-- **Opposing epic-monic components reflect actual outgoing-zero mapped exactness.**

For the same data with S.g=0, Epi(τ.app S.X₁) and Mono(τ.app S.X₂),
\[
 (S\mathrm{map}G).\mathrm{Exact}\Longrightarrow(S\mathrm{map}F).\mathrm{Exact}.
\]
The target zero outgoing defect forces the source to vanish through the monic map.

Source: outgoingCoefficientDefectMap_mono_of_left_epi_middle_mono and actual defect exactness. -/
lemma map_exact_reflected_by_outgoing_left_epi_middle_mono
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0)
    [Epi (τ.app S.X₁)] [Mono (τ.app S.X₂)] (hG : (S.map G).Exact) :
    (S.map F).Exact := by
  letI := outgoingCoefficientDefectMap_mono_of_left_epi_middle_mono S τ hS hg
  have hz := (map_exact_iff_outgoingCoefficientDefect_isZero S G hS hg).mp hG
  apply (map_exact_iff_outgoingCoefficientDefect_isZero S F hS hg).mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (outgoingCoefficientDefectMap S τ)).1
  rw [Category.id_comp, CategoryTheory.Limits.zero_comp]
  exact hz.eq_of_tgt _ _

/-- **The same weaker components preserve the original primitive kernel diagram.**

For actual incoming-zero exact S and the displayed epic-monic components,
\[
 F\text{ preserves }\ker(S.g)\Longrightarrow G\text{ preserves }\ker(S.g).
\]
Only parallelPair(S.g,0) is transported; global finite-limit preservation is absent.

Source: the actual incoming-zero preservation law and one-zero primitive exactness. -/
lemma preservesKernel_preserved_by_middle_epi_right_mono
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0)
    [Epi (τ.app S.X₂)] [Mono (τ.app S.X₃)]
    [PreservesLimit (parallelPair S.g 0) F] : PreservesLimit (parallelPair S.g 0) G :=
  (map_exact_iff_preservesKernel_of_f_zero S G hS hf).mp
    (map_exact_preserved_by_incoming_middle_epi_right_mono S τ hS hf
      ((map_exact_iff_preservesKernel_of_f_zero S F hS hf).mpr inferInstance))

/-- **The dual weaker components reflect the original primitive cokernel diagram.**

For actual outgoing-zero exact S, Epi(τ.app S.X₁) and Mono(τ.app S.X₂),
\[
 G\text{ preserves }\operatorname{coker}(S.f)
   \Longrightarrow F\text{ preserves }\operatorname{coker}(S.f).
\]
The transported colimit is the original parallelPair(S.f,0).

Source: the actual outgoing-zero reflection law and one-zero primitive exactness. -/
lemma preservesCokernel_reflected_by_left_epi_middle_mono
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0)
    [Epi (τ.app S.X₁)] [Mono (τ.app S.X₂)]
    [PreservesColimit (parallelPair S.f 0) G] : PreservesColimit (parallelPair S.f 0) F :=
  (map_exact_iff_preservesCokernel_of_g_zero S F hS hg).mp
    (map_exact_reflected_by_outgoing_left_epi_middle_mono S τ hS hg
      ((map_exact_iff_preservesCokernel_of_g_zero S G hS hg).mpr inferInstance))

end CategoryTheory.ShortComplex
