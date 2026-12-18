/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectExactRows
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomology

/-!
# Actual local row isomorphisms and second-stage exactness reflection

Let C,D,E be abelian with independent universes, F : C ⥤ D,G : D ⥤ E
preserve zero morphisms and S be actually exact. For an incoming-zero S,
preserving the actual mapped-kernel diagram makes the second comparison
invertible. The native six-term sequence then has zero objects at positions
2 and 5, so exactness makes map 3→4 an isomorphism. The explicit incoming
defect row retains that actual isomorphism.

The outgoing-zero dual uses the mapped-cokernel diagram. If G is faithful,
the actual defect identification with G of the first defect reflects mapped
exactness in both directions, without global coefficient exactness or fullness.

Source: native ComposableArrows.Exact.isIso_map' and actual defect-homology models.
-/

public section

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **Preserving the actual mapped kernel makes the incoming row's first map an isomorphism.**

For actual S.Exact,S.f=0 and G preserving parallelPair(F.map S.g,0),
\[
 \mathrm{IsIso}\bigl(GD_L(S,F)\to D_L(S,F\star G)\bigr).
\]
The native zero objects and exact sequence earn the result, not an expected row map.

Source: native exact-sequence local isomorphism criterion and actual incoming row. -/
lemma incomingCoefficientDefectRow_first_isIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair (F.map S.g) 0) G]
    (hS : S.Exact) (hf : S.f = 0) : IsIso (incomingCoefficientDefectRow S F G hS hf).f := by
  let K := incomingCoefficientCompositionSequence S F G
  let hK := incomingCoefficientCompositionSequence_exact S F G
  have hz2 : IsZero (K.obj 2) := isZero_kernel_of_mono (kernelComparison (F.map S.g) G)
  have hz5 : IsZero (K.obj 5) := isZero_cokernel_of_epi (kernelComparison (F.map S.g) G)
  have h23 : K.map' 2 3 = 0 := hz2.eq_of_src _ _
  have h45 : K.map' 4 5 = 0 := hz5.eq_of_tgt _ _
  letI : IsIso (K.map' 3 4) := hK.isIso_map' 2 (by decide) h23 h45
  change IsIso ((incomingCoefficientCompositionTailFirstIso S F G hS hf).inv ≫
    K.map' 3 4 ≫ (incomingCoefficientCompositionMiddleIso S F G).hom)
  infer_instance

/-- **Preserving the actual mapped cokernel makes the outgoing row's last map an isomorphism.**

For actual S.Exact,S.g=0 and G preserving parallelPair(F.map S.f,0),
\[
 \mathrm{IsIso}\bigl(D_R(S,F\star G)\to GD_R(S,F)\bigr).
\]
The native exact sequence has zero objects at positions 0 and 3.

Source: native exact-sequence local isomorphism criterion and actual outgoing row. -/
lemma outgoingCoefficientDefectRow_last_isIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (F.map S.f) 0) G]
    (hS : S.Exact) (hg : S.g = 0) : IsIso (outgoingCoefficientDefectRow S F G hS hg).g := by
  let K := outgoingCoefficientCompositionSequence S F G
  let hK := outgoingCoefficientCompositionSequence_exact S F G
  have hz0 : IsZero (K.obj 0) := isZero_kernel_of_mono (cokernelComparison (F.map S.f) G)
  have hz3 : IsZero (K.obj 3) := isZero_cokernel_of_epi (cokernelComparison (F.map S.f) G)
  have h01 : K.map' 0 1 = 0 := hz0.eq_of_src _ _
  have h23 : K.map' 2 3 = 0 := hz3.eq_of_tgt _ _
  letI : IsIso (K.map' 1 2) := hK.isIso_map' 0 (by decide) h01 h23
  change IsIso ((outgoingCoefficientCompositionMiddleIso S F G).inv ≫
    K.map' 1 2 ≫ (outgoingCoefficientCompositionHeadLastIso S F G hS hg).hom)
  infer_instance

private lemma actualFaithfulZeroReflection
    (G : D ⥤ E) [G.PreservesZeroMorphisms] [G.Faithful] (X : D) :
    IsZero (G.obj X) ↔ IsZero X := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  constructor
  · intro h
    apply G.map_injective
    rw [G.map_id, G.map_zero]
    exact h
  · intro h
    rw [← G.map_id, h, G.map_zero]

/-- **A faithful second coefficient reflects actual incoming-zero mapped exactness under one
kernel diagram.**

For actual S.Exact,S.f=0, zero-preserving F,G, faithful G and preservation
of parallelPair(F.map S.g,0),
\[
 (S\mathrm{map}(F\star G)).\mathrm{Exact}\iff(S\mathrm{map}F).\mathrm{Exact}.
\]
The actual defect is G of the original defect; no global exactness or fullness is assumed.

Source: incomingCoefficientDefectIsoCoefficient and actual faithful zero reflection. -/
lemma incoming_two_coefficients_exact_reflection
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [G.Faithful]
    [PreservesLimit (parallelPair (F.map S.g) 0) G]
    (hS : S.Exact) (hf : S.f = 0) :
    (S.map (F ⋙ G)).Exact ↔ (S.map F).Exact := by
  rw [map_exact_iff_incomingCoefficientDefect_isZero S (F ⋙ G) hS hf,
    map_exact_iff_incomingCoefficientDefect_isZero S F hS hf]
  have he : IsZero (incomingCoefficientDefect S (F ⋙ G)) ↔
      IsZero (G.obj (incomingCoefficientDefect S F)) := by
    constructor
    · intro h
      exact IsZero.of_iso h (incomingCoefficientDefectIsoCoefficient S F G hS hf).symm
    · intro h
      exact IsZero.of_iso h (incomingCoefficientDefectIsoCoefficient S F G hS hf)
  exact he.trans (actualFaithfulZeroReflection G _)

/-- **A faithful second coefficient reflects actual outgoing-zero mapped exactness under one
cokernel diagram.**

For actual S.Exact,S.g=0, zero-preserving F,G, faithful G and preservation
of parallelPair(F.map S.f,0),
\[
 (S\mathrm{map}(F\star G)).\mathrm{Exact}\iff(S\mathrm{map}F).\mathrm{Exact}.
\]
The actual native outgoing defect is G of the first defect, with no global exactness premise.

Source: outgoingCoefficientDefectIsoCoefficient and actual faithful zero reflection. -/
lemma outgoing_two_coefficients_exact_reflection
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [G.Faithful]
    [PreservesColimit (parallelPair (F.map S.f) 0) G]
    (hS : S.Exact) (hg : S.g = 0) :
    (S.map (F ⋙ G)).Exact ↔ (S.map F).Exact := by
  rw [map_exact_iff_outgoingCoefficientDefect_isZero S (F ⋙ G) hS hg,
    map_exact_iff_outgoingCoefficientDefect_isZero S F hS hg]
  have he : IsZero (outgoingCoefficientDefect S (F ⋙ G)) ↔
      IsZero (G.obj (outgoingCoefficientDefect S F)) := by
    constructor
    · intro h
      exact IsZero.of_iso h (outgoingCoefficientDefectIsoCoefficient S F G hS hg).symm
    · intro h
      exact IsZero.of_iso h (outgoingCoefficientDefectIsoCoefficient S F G hS hg)
  exact he.trans (actualFaithfulZeroReflection G _)

end CategoryTheory.ShortComplex

