/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.IncomingCoefficientCompositionSequence
public import MathlibExt.Algebra.Homology.ShortComplex.OutgoingCoefficientCompositionSequence

/-!
# Primitive preservation criteria for actual coefficient-composition defects

Let C,D,E be abelian with independent universes, F : C ⥤ D,G : D ⥤ E
preserve zero morphisms and S : ShortComplex C. Preservation of the actual
source kernel by F makes the first incoming comparison an isomorphism, so
the direct two-coefficient incoming defect becomes the second-stage defect.
The outgoing dual uses preservation of the actual source cokernel by F.

If instead G preserves the actual mapped source-arrow kernel/cokernel,
the direct defect is the kernel/cokernel of G applied to the original comparison.
For exact one-zero sources the original comparison is zero, and its second
coefficient diagram is automatically preserved. The resulting defect is
G applied to the first defect, without global exactness or projectivity assumptions.

Source: actual comparison composition and native kernel/cokernel composition isomorphisms.
-/

public section

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **Preserving the actual first source kernel descends the direct incoming defect to the second
stage.**

For C,D,E,F,G,S as above, assume only F preserves parallelPair(S.g,0). Then
\[
 D_L(S,F\star G)\cong D_L(S\mathrm{map}F,G).
\]
The actual first comparison is an isomorphism and its G image is epic.

Source: incomingCoefficientCompositionMiddleIso and native cokernelEpiComp. -/
noncomputable def incomingCoefficientDefectIsoSecondStage
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair S.g 0) F] :
    incomingCoefficientDefect S (F ⋙ G) ≅ incomingCoefficientDefect (S.map F) G :=
  (incomingCoefficientCompositionMiddleIso S F G).symm ≪≫
    cokernelEpiComp (G.map (kernelComparison S.g F)) (kernelComparison (F.map S.g) G)

/-- **Preserving the actual first source cokernel descends the direct outgoing defect to the
second stage.**

For the same abelian categories and zero-preserving coefficients, assume F preserves
parallelPair(S.f,0). The actual dual comparison yields
\[
 D_R(S,F\star G)\cong D_R(S\mathrm{map}F,G).
\]
The G image of the first cokernel comparison is monic.

Source: outgoingCoefficientCompositionMiddleIso and native kernelCompMono. -/
noncomputable def outgoingCoefficientDefectIsoSecondStage
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair S.f 0) F] :
    outgoingCoefficientDefect S (F ⋙ G) ≅ outgoingCoefficientDefect (S.map F) G :=
  (outgoingCoefficientCompositionMiddleIso S F G).symm ≪≫
    kernelCompMono (cokernelComparison (F.map S.f) G) (G.map (cokernelComparison S.f F))

/-- **Preserving the actual mapped kernel identifies the direct incoming defect with the
transformed comparison cokernel.**

For C,D,E,F,G,S, assume G preserves parallelPair(F.map S.g,0). Then
\[
 D_L(S,F\star G)\cong\operatorname{coker}(G(\kappa_{F,S.g})).
\]
There is no requirement that F preserve the original kernel diagram.

Source: incomingCoefficientCompositionMiddleIso and native cokernelCompIsIso. -/
noncomputable def incomingCoefficientDefectIsoTransformedComparison
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair (F.map S.g) 0) G] :
    incomingCoefficientDefect S (F ⋙ G) ≅ cokernel (G.map (kernelComparison S.g F)) :=
  (incomingCoefficientCompositionMiddleIso S F G).symm ≪≫
    cokernelCompIsIso (G.map (kernelComparison S.g F)) (kernelComparison (F.map S.g) G)

/-- **Preserving the actual mapped cokernel identifies the direct outgoing defect with the
transformed comparison kernel.**

For the same abelian categories and coefficients, assume G preserves parallelPair(F.map S.f,0).
Then the actual comparisons give
\[
 D_R(S,F\star G)\cong\ker(G(q_{F,S.f})).
\]
No cokernel-preservation premise is added for F.

Source: outgoingCoefficientCompositionMiddleIso and native kernelIsIsoComp. -/
noncomputable def outgoingCoefficientDefectIsoTransformedComparison
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (F.map S.f) 0) G] :
    outgoingCoefficientDefect S (F ⋙ G) ≅ kernel (G.map (cokernelComparison S.f F)) :=
  (outgoingCoefficientCompositionMiddleIso S F G).symm ≪≫
    kernelIsIsoComp (cokernelComparison (F.map S.f) G) (G.map (cokernelComparison S.f F))

/-- **An exact incoming-zero source carries its defect through G under the one actual
mapped-kernel condition.**

For actual S.Exact and S.f=0, if G preserves parallelPair(F.map S.g,0),
\[
 D_L(S,F\star G)\cong G(D_L(S,F)).
\]
The cokernel of the original zero comparison is automatically preserved by G.

Source: the actual transformed-comparison isomorphism and
incomingCoefficientCompositionTailFirstIso. -/
noncomputable def incomingCoefficientDefectIsoCoefficient
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair (F.map S.g) 0) G]
    (hS : S.Exact) (hf : S.f = 0) :
    incomingCoefficientDefect S (F ⋙ G) ≅ G.obj (incomingCoefficientDefect S F) :=
  incomingCoefficientDefectIsoTransformedComparison S F G ≪≫
    incomingCoefficientCompositionTailFirstIso S F G hS hf

/-- **An exact outgoing-zero source carries its defect through G under the one actual
mapped-cokernel condition.**

For actual S.Exact and S.g=0, if G preserves parallelPair(F.map S.f,0),
\[
 D_R(S,F\star G)\cong G(D_R(S,F)).
\]
The kernel of the original zero comparison is automatically preserved by G.

Source: the actual transformed-comparison isomorphism and
outgoingCoefficientCompositionHeadLastIso. -/
noncomputable def outgoingCoefficientDefectIsoCoefficient
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (F.map S.f) 0) G]
    (hS : S.Exact) (hg : S.g = 0) :
    outgoingCoefficientDefect S (F ⋙ G) ≅ G.obj (outgoingCoefficientDefect S F) :=
  outgoingCoefficientDefectIsoTransformedComparison S F G ≪≫
    outgoingCoefficientCompositionHeadLastIso S F G hS hg

/-- **A preserved first kernel reduces direct kernel preservation exactly to the actual second
kernel.**

For C,D,E,F,G,S with F preserving parallelPair(S.g,0),
\[
 (F\star G)\text{ preserves }\ker(S.g)
 \iff G\text{ preserves }\ker(F(S.g)).
\]
The equivalence uses the actual ordered comparison morphisms, not a functor exactness premise.

Source: kernelComparison_two_coefficients and native comparison-isomorphism interfaces. -/
lemma preservesKernel_two_coefficients_iff
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair S.g 0) F] :
    PreservesLimit (parallelPair S.g 0) (F ⋙ G) ↔
      PreservesLimit (parallelPair (F.map S.g) 0) G := by
  let e := G.mapIso (PreservesKernel.iso F S.g)
  have hb : kernelComparison (F.map S.g) G = e.inv ≫ kernelComparison S.g (F ⋙ G) := by
    rw [kernelComparison_two_coefficients]
    change kernelComparison (F.map S.g) G = e.inv ≫ (e.hom ≫ _)
    rw [Iso.inv_hom_id_assoc]
  constructor
  · intro h
    letI : PreservesLimit (parallelPair S.g 0) (F ⋙ G) := h
    letI : IsIso (kernelComparison (F.map S.g) G) := by rw [hb]; infer_instance
    exact PreservesKernel.of_iso_comparison (G := G) (f := F.map S.g)
  · intro h
    letI : PreservesLimit (parallelPair (F.map S.g) 0) G := h
    letI : IsIso (kernelComparison S.g (F ⋙ G)) := by
      rw [kernelComparison_two_coefficients]
      infer_instance
    exact PreservesKernel.of_iso_comparison (G := F ⋙ G) (f := S.g)

/-- **A preserved first cokernel reduces direct cokernel preservation exactly to the actual second
cokernel.**

For the same categories and coefficients, with F preserving parallelPair(S.f,0),
\[
 (F\star G)\text{ preserves }\operatorname{coker}(S.f)
 \iff G\text{ preserves }\operatorname{coker}(F(S.f)).
\]
The dual comparison order and native inverse directions remain explicit.

Source: cokernelComparison_two_coefficients and native comparison-isomorphism interfaces. -/
lemma preservesCokernel_two_coefficients_iff
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair S.f 0) F] :
    PreservesColimit (parallelPair S.f 0) (F ⋙ G) ↔
      PreservesColimit (parallelPair (F.map S.f) 0) G := by
  let e := G.mapIso (PreservesCokernel.iso F S.f)
  have hb : cokernelComparison (F.map S.f) G = cokernelComparison S.f (F ⋙ G) ≫ e.hom := by
    rw [cokernelComparison_two_coefficients]
    change cokernelComparison (F.map S.f) G = (_ ≫ e.inv) ≫ e.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  constructor
  · intro h
    letI : PreservesColimit (parallelPair S.f 0) (F ⋙ G) := h
    letI : IsIso (cokernelComparison (F.map S.f) G) := by rw [hb]; infer_instance
    exact PreservesCokernel.of_iso_comparison (G := G) (f := F.map S.f)
  · intro h
    letI : PreservesColimit (parallelPair (F.map S.f) 0) G := h
    letI : IsIso (cokernelComparison S.f (F ⋙ G)) := by
      rw [cokernelComparison_two_coefficients]
      infer_instance
    exact PreservesCokernel.of_iso_comparison (G := F ⋙ G) (f := S.f)

end CategoryTheory.ShortComplex

