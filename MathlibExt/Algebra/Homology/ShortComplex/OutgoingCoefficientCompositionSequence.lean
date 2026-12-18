/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientComparisonComposition

/-!
# The actual native six-term sequence of outgoing coefficient comparisons

Let C,D,E be abelian, F : C ⥤ D,G : D ⥤ E preserve zero morphisms and
S : ShortComplex C. The dual comparison order has a=cokernelComparison(F.map S.f,G)
and b=G.map(cokernelComparison S.f F). The native kernelCokernelCompSequence
of these actual morphisms is exact and its middle kernel is D_R(S,F⋙G).
Its first kernel is D_R(S.map F,G).

For actually exact outgoing-zero S, b is zero. Native preservation of its
zero kernel identifies the third sequence object with G(D_R(S,F)). The
native connecting map remains negative and the original endpoint maps remain
monic/epic. No expected exact sequence or preservation of arbitrary diagrams is supplied.

Source: native kernelCokernelCompSequence and actual cokernel comparison composition.
-/

public section

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **The actual two outgoing comparisons define the existing native six-term sequence.**

For C,D,E,F,G,S as above, put a=qG and b=GqF. The actual native sequence is
\[
 \ker a\to\ker(ab)\to\ker b\to\operatorname{coker}a
 \to\operatorname{coker}(ab)\to\operatorname{coker}b.
\]
The arrows are the original native composition sequence of these two comparisons.

Source: native kernelCokernelCompSequence. -/
noncomputable def outgoingCoefficientCompositionSequence
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] : ComposableArrows E 5 :=
  kernelCokernelCompSequence (cokernelComparison (F.map S.f) G)
    (G.map (cokernelComparison S.f F))

/-- **The actual outgoing comparison composition sequence is native exact.**

For the same abelian categories, zero-preserving coefficients and original S,
\[
 \mathrm{Exact}(K_{q_G,Gq_F}).
\]
The exactness is earned by the native kernel/cokernel composition theorem.

Source: kernelCokernelCompSequence_exact. -/
lemma outgoingCoefficientCompositionSequence_exact
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (outgoingCoefficientCompositionSequence S F G).Exact :=
  kernelCokernelCompSequence_exact (cokernelComparison (F.map S.f) G)
    (G.map (cokernelComparison S.f F))

/-- **The actual outgoing sequence preserves the native monic first and epic last maps.**

For C,D,E,F,G,S as above,
\[
 \mathrm{Mono}(K_{0\to1}),\qquad\mathrm{Epi}(K_{4\to5}).
\]
No endpoint property is supplied as sequence data.

Source: native kernelCokernelCompSequence endpoint instances. -/
lemma outgoingCoefficientCompositionSequence_endpoints
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    Mono ((outgoingCoefficientCompositionSequence S F G).map' 0 1) ∧
      Epi ((outgoingCoefficientCompositionSequence S F G).map' 4 5) := by
  change Mono ((kernelCokernelCompSequence _ _).map' 0 1) ∧
    Epi ((kernelCokernelCompSequence _ _).map' 4 5)
  exact ⟨inferInstance, inferInstance⟩

/-- **The actual outgoing sequence retains the native negative connecting-map convention.**

For the two actual comparison morphisms a=qG and b=GqF,
\[
 K_{2\to3}=-\iota_{\ker b}\,\pi_{\operatorname{coker}a}.
\]
The map is the native snake/composition boundary, not a relabeled positive composite.

Source: kernelCokernelCompSequence.δ_fac. -/
lemma outgoingCoefficientCompositionSequence_delta
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (outgoingCoefficientCompositionSequence S F G).map' 2 3 =
      - kernel.ι (G.map (cokernelComparison S.f F)) ≫
        cokernel.π (cokernelComparison (F.map S.f) G) :=
  kernelCokernelCompSequence.δ_fac (cokernelComparison (F.map S.f) G)
    (G.map (cokernelComparison S.f F))

/-- **The first actual outgoing sequence kernel is the second-stage outgoing defect.**

For the same categories, coefficients and original S,
\[
 K_0\cong D_R(S\mathrm{map}F,G).
\]
The source first arrow is the actual F.map S.f.

Source: native composition-sequence object data and outgoingCoefficientDefect. -/
noncomputable def outgoingCoefficientCompositionFirstIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (outgoingCoefficientCompositionSequence S F G).obj 0 ≅
      outgoingCoefficientDefect (S.map F) G := Iso.refl _

/-- **The actual middle outgoing sequence kernel is the direct two-coefficient defect.**

For C,D,E,F,G,S as above, the actual comparison composition gives
\[
 K_1\cong D_R(S,F\star G).
\]
The isomorphism is native kernelIsoOfEq of the proved dual comparison equation.

Source: cokernelComparison_two_coefficients and native kernelIsoOfEq. -/
noncomputable def outgoingCoefficientCompositionMiddleIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (outgoingCoefficientCompositionSequence S F G).obj 1 ≅
      outgoingCoefficientDefect S (F ⋙ G) :=
  kernelIsoOfEq (cokernelComparison_two_coefficients S F G).symm

/-- **An exact outgoing-zero source identifies the third sequence kernel with G of its first
defect.**

For actual S.Exact and S.g=0, the original zero comparison is preserved by any G,
so the native object isomorphism gives
\[
 K_2\cong G(D_R(S,F)).
\]
No kernel preservation of arbitrary arrows is assumed.

Source: outgoingCoefficientComparison_eq_zero and native PreservesKernel.iso. -/
noncomputable def outgoingCoefficientCompositionHeadLastIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) :
    (outgoingCoefficientCompositionSequence S F G).obj 2 ≅
      G.obj (outgoingCoefficientDefect S F) := by
  letI : PreservesLimit (parallelPair (cokernelComparison S.f F) 0) G :=
    preservesKernel_zero' G _ (outgoingCoefficientComparison_eq_zero S F hS hg)
  exact (PreservesKernel.iso G (cokernelComparison S.f F)).symm

/-- **The actual three-kernel head is a native exact short complex.**

For C,D,E,F,G,S and the actual native exactness witness h,
\[
 \mathrm{Exact}(K_0\to K_1\to K_2).
\]
Its maps and zero-composite proof are the original native sequence data.

Source: native ComposableArrows.Exact.exact'. -/
lemma outgoingCoefficientComposition_head_exact
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    let h := outgoingCoefficientCompositionSequence_exact S F G
    ((outgoingCoefficientCompositionSequence S F G).sc' h.toIsComplex 0 1 2).Exact :=
  (outgoingCoefficientCompositionSequence_exact S F G).exact' 0 1 2

end CategoryTheory.ShortComplex

