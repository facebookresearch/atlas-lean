/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientComparisonComposition

/-!
# The actual native six-term sequence of incoming coefficient comparisons

Let C,D,E be abelian with independent universes, F : C ⥤ D,G : D ⥤ E
preserve zero morphisms and S : ShortComplex C. Apply the existing native
kernelCokernelCompSequence to a=G.map(kernelComparison S.g F) and
b=kernelComparison(F.map S.g,G). The proved actual comparison composition
identifies its middle cokernel with the direct incoming defect D_L(S,F⋙G).
Its final cokernel is D_L(S.map F,G).

The native sequence is exact, has monic first map and epic last map, and
uses its original negative connecting-map convention. For actually exact
incoming-zero S, a is zero; native zero-arrow preservation then identifies
the preceding cokernel with G(D_L(S,F)), without exactness of either functor.

Source: native kernelCokernelCompSequence and actual coefficient comparison composition.
-/

public section

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **The actual two incoming comparisons define the existing native six-term sequence.**

For C,D,E,F,G and original S as above, put a=GκF and b=κG. The native sequence is
\[
 \ker a\to\ker(ab)\to\ker b\to\operatorname{coker}a
 \to\operatorname{coker}(ab)\to\operatorname{coker}b.
\]
No sequence exactness or connecting-map value is supplied as an input.

Source: native kernelCokernelCompSequence. -/
noncomputable def incomingCoefficientCompositionSequence
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] : ComposableArrows E 5 :=
  kernelCokernelCompSequence (G.map (kernelComparison S.g F))
    (kernelComparison (F.map S.g) G)

/-- **The actual incoming coefficient composition sequence is native exact.**

For the same abelian categories, zero-preserving coefficients and original S,
\[
 \mathrm{Exact}(K_{\kappa_F,\kappa_G}).
\]
The theorem is the native kernel/cokernel composition exactness interface.

Source: kernelCokernelCompSequence_exact. -/
lemma incomingCoefficientCompositionSequence_exact
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (incomingCoefficientCompositionSequence S F G).Exact :=
  kernelCokernelCompSequence_exact (G.map (kernelComparison S.g F))
    (kernelComparison (F.map S.g) G)

/-- **The actual first incoming-sequence map is monic and its last map is epic.**

For C,D,E,F,G,S as above, the native sequence has
\[
 \mathrm{Mono}(K_{0\to1}),\qquad\mathrm{Epi}(K_{4\to5}).
\]
The properties are earned by the existing native composition sequence.

Source: native kernelCokernelCompSequence endpoint instances. -/
lemma incomingCoefficientCompositionSequence_endpoints
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    Mono ((incomingCoefficientCompositionSequence S F G).map' 0 1) ∧
      Epi ((incomingCoefficientCompositionSequence S F G).map' 4 5) := by
  change Mono ((kernelCokernelCompSequence _ _).map' 0 1) ∧
    Epi ((kernelCokernelCompSequence _ _).map' 4 5)
  exact ⟨inferInstance, inferInstance⟩

/-- **The actual incoming-sequence connecting map retains the native negative sign.**

For the actual a=GκF and b=κG, the third native sequence map is
\[
 K_{2\to3}=-\iota_{\ker b}\,\pi_{\operatorname{coker}a}.
\]
The sign is the native snake/composition convention, without relabeling.

Source: kernelCokernelCompSequence.δ_fac. -/
lemma incomingCoefficientCompositionSequence_delta
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (incomingCoefficientCompositionSequence S F G).map' 2 3 =
      - kernel.ι (kernelComparison (F.map S.g) G) ≫
        cokernel.π (G.map (kernelComparison S.g F)) :=
  kernelCokernelCompSequence.δ_fac (G.map (kernelComparison S.g F))
    (kernelComparison (F.map S.g) G)

/-- **The actual middle sequence cokernel is the direct two-coefficient incoming defect.**

For the same categories, coefficients and original S, the actual comparison composition gives
\[
 K_4\cong D_L(S,F\star G).
\]
The isomorphism is cokernelIsoOfEq of the proved comparison equation.

Source: kernelComparison_two_coefficients and native cokernelIsoOfEq. -/
noncomputable def incomingCoefficientCompositionMiddleIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (incomingCoefficientCompositionSequence S F G).obj 4 ≅
      incomingCoefficientDefect S (F ⋙ G) :=
  cokernelIsoOfEq (kernelComparison_two_coefficients S F G).symm

/-- **The actual final sequence cokernel is the second-stage incoming defect.**

For C,D,E,F,G,S as above, the original native object is
\[
 K_5\cong D_L(S\mathrm{map}F,G).
\]
The source arrow of S.map F is the actual F.map S.g.

Source: native composition-sequence object data and incomingCoefficientDefect. -/
noncomputable def incomingCoefficientCompositionLastIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    (incomingCoefficientCompositionSequence S F G).obj 5 ≅
      incomingCoefficientDefect (S.map F) G := Iso.refl _

/-- **An exact incoming-zero source identifies the first tail cokernel with the second coefficient
of its defect.**

For actual S.Exact and S.f=0, the native zero comparison and preserved zero cokernel give
\[
 K_3\cong G(D_L(S,F)).
\]
No cokernel preservation of arbitrary morphisms is assumed for G.

Source: incomingCoefficientComparison_eq_zero and native PreservesCokernel.iso. -/
noncomputable def incomingCoefficientCompositionTailFirstIso
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) :
    (incomingCoefficientCompositionSequence S F G).obj 3 ≅
      G.obj (incomingCoefficientDefect S F) := by
  letI : PreservesColimit (parallelPair (kernelComparison S.g F) 0) G :=
    preservesCokernel_zero' G _ (incomingCoefficientComparison_eq_zero S F hS hf)
  exact (PreservesCokernel.iso G (kernelComparison S.g F)).symm

/-- **The actual three-cokernel tail is a native exact short complex.**

For C,D,E,F,G,S and the proved native exactness witness h, the actual tail satisfies
\[
 \mathrm{Exact}(K_3\to K_4\to K_5).
\]
The two maps and zero-composite proof are the native sequence's original ones.

Source: native ComposableArrows.Exact.exact'. -/
lemma incomingCoefficientComposition_tail_exact
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    let h := incomingCoefficientCompositionSequence_exact S F G
    ((incomingCoefficientCompositionSequence S F G).sc' h.toIsComplex 3 4 5).Exact :=
  (incomingCoefficientCompositionSequence_exact S F G).exact' 3 4 5

end CategoryTheory.ShortComplex

