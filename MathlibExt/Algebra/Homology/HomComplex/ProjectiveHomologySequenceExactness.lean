/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyReaderNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.ProjectiveFamilyCycleLift

/-!
# Exactness of original homology maps detected by projective quotient lifts

A separating projective family tests exactness of an actual short complex by
lifting its cycles. The canonical projective reader carries this native test to
cohomology classes of the original single-source Hom complexes. The only sequence
premise is that the original pair of complex maps has zero composite; exactness
of its homology sequence is the conclusion detected by the quotient lifts.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v uI

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L M : CochainComplex C ℤ} {n : ℤ}

/-- **Exactness of the actual native homology sequence is equivalent to projective quotient lifts.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, an indexed separating
projective family $P_i$, integer complexes $K,L,M$, $n\in\mathbb Z$ and original
maps $a:K\to L$, $b:L\to M$ with $a;b=0$. Let $S_n$ be the actual short complex
$H^n(K)\xrightarrow{H^n(a)}H^n(L)\xrightarrow{H^n(b)}H^n(M)$.
Then $S_n$ is exact if and only if every original
$y\in H^n\operatorname{Hom}(P_i[0],L)$ with $b_*y=0$ admits
$x\in H^n\operatorname{Hom}(P_i[0],K)$ satisfying $a_*x=y$.
All differentials, native homology objects and original maps are retained.

Source: derived here. -/
lemma homologySequence_exact_iff_projective_quotient_lifts
    (a : K ⟶ L) (b : L ⟶ M) (hab : a ≫ b = 0)
    {ι : Type uI} (P : ι → C) [∀ i, Projective (P i)]
    (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    (ShortComplex.mk (HomologicalComplex.homologyMap a n)
      (HomologicalComplex.homologyMap b n)
      (by rw [← HomologicalComplex.homologyMap_comp, hab,
        HomologicalComplex.homologyMap_zero])).Exact ↔
      ∀ i (y : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) L n),
        CohomologyClass.postcompAddHom b y = 0 →
          ∃ x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n,
            CohomologyClass.postcompAddHom a x = y := by
  let S : ShortComplex C := ShortComplex.mk (HomologicalComplex.homologyMap a n)
    (HomologicalComplex.homologyMap b n)
    (by rw [← HomologicalComplex.homologyMap_comp, hab, HomologicalComplex.homologyMap_zero])
  change S.Exact ↔ _
  rw [ShortComplex.exact_iff_projective_family_cycle_lifts P hP S]
  constructor
  · intro h i y hy
    have hy' : projectiveHomologyReader (P i) L n y ≫
        HomologicalComplex.homologyMap b n = 0 := by
      have e := congrArg (projectiveHomologyReader (P i) M n) hy
      simpa only [projectiveHomologyReader_complex_naturality, map_zero] using e
    obtain ⟨f, hf⟩ := h i (projectiveHomologyReader (P i) L n y) hy'
    refine ⟨(projectiveHomologyReader (P i) K n).symm f, ?_⟩
    apply (projectiveHomologyReader (P i) L n).injective
    simpa only [projectiveHomologyReader_complex_naturality, AddEquiv.apply_symm_apply]
      using hf
  · intro h i f hf
    have hy : CohomologyClass.postcompAddHom b
        ((projectiveHomologyReader (P i) L n).symm f) = 0 := by
      apply (projectiveHomologyReader (P i) M n).injective
      simpa only [projectiveHomologyReader_complex_naturality, AddEquiv.apply_symm_apply,
        map_zero] using hf
    obtain ⟨x, hx⟩ := h i ((projectiveHomologyReader (P i) L n).symm f) hy
    refine ⟨projectiveHomologyReader (P i) K n x, ?_⟩
    have e := congrArg (projectiveHomologyReader (P i) L n) hx
    simpa only [projectiveHomologyReader_complex_naturality, AddEquiv.apply_symm_apply]
      using e

end CochainComplex.HomComplex
