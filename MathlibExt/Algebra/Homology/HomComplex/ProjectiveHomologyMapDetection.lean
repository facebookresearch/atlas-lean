/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyReaderNaturality
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Balanced
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Actual homology maps detected by projective-source cohomology quotients

The canonical projective reader identifies each original single-source quotient
with morphisms into the native homology object. Its proved complex-map naturality
therefore transports native separating and projective lifting criteria to the
earned quotient maps. This detects mono, epi and iso of an actual homology map
without a zero-differential or derived-functor hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v uI

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℤ} {n : ℤ}

/-- **The actual homology maps agree exactly when all projective-source quotient maps agree.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, an indexed separating
projective family $P_i$, integer complexes $K,L$, $n\in\mathbb Z$ and
original maps $a,b:K\to L$. Then $H^n(a)=H^n(b)$ if and only if
$a_*x=b_*x$ for every $x\in H^n\operatorname{Hom}(P_i[0],K)$ and every $i$.
The test uses the original complex maps and the canonical reader.

Source: derived here. -/
lemma homologyMap_eq_iff_projective_quotients_eq (a b : K ⟶ L)
    {ι : Type uI} (P : ι → C) [∀ i, Projective (P i)]
    (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    HomologicalComplex.homologyMap a n = HomologicalComplex.homologyMap b n ↔
      ∀ i (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n),
        CohomologyClass.postcompAddHom a x = CohomologyClass.postcompAddHom b x := by
  constructor
  · intro hab i x
    apply (projectiveHomologyReader (P i) L n).injective
    rw [projectiveHomologyReader_complex_naturality,
      projectiveHomologyReader_complex_naturality, hab]
  · intro h
    apply hP (HomologicalComplex.homologyMap a n) (HomologicalComplex.homologyMap b n)
    intro Q hQ f
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff P Q).1 hQ
    have he := congrArg (projectiveHomologyReader (P i) L n)
      (h i ((projectiveHomologyReader (P i) K n).symm f))
    simpa only [projectiveHomologyReader_complex_naturality, AddEquiv.apply_symm_apply] using he

/-- **Zero of an original homology map is detected by the same projective quotients.**
For abelian $C$, an indexed separating projective family $P_i$, integer complexes
$K,L$, degree $n\in\mathbb Z$ and $a:K\to L$, the native map $H^n(a)$ is zero
exactly when $a_*x=0$ for every original projective-source cohomology class $x$.
The reader is additive, so the statement compares actual zero morphisms and classes.

Source: derived here. -/
lemma homologyMap_eq_zero_iff_projective_quotients_zero (a : K ⟶ L)
    {ι : Type uI} (P : ι → C) [∀ i, Projective (P i)]
    (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    HomologicalComplex.homologyMap a n = 0 ↔
      ∀ i (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n),
        CohomologyClass.postcompAddHom a x = 0 := by
  constructor
  · intro ha i x
    apply (projectiveHomologyReader (P i) L n).injective
    simp only [projectiveHomologyReader_complex_naturality, ha, comp_zero, map_zero]
  · intro h
    apply hP (HomologicalComplex.homologyMap a n) 0
    intro Q hQ f
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff P Q).1 hQ
    have he := congrArg (projectiveHomologyReader (P i) L n)
      (h i ((projectiveHomologyReader (P i) K n).symm f))
    simpa only [projectiveHomologyReader_complex_naturality, AddEquiv.apply_symm_apply,
      map_zero, comp_zero] using he

/-- **A separating projective family detects mono of the actual native homology map.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, an indexed family $P_i$ of
projective objects with native separating object range, integer complexes $K,L$,
$n\in\mathbb Z$ and an original complex map $a:K\to L$.
Then $H^n(a)$ is mono if and only if every earned quotient map
$a_*:H^n\operatorname{Hom}(P_i[0],K)\to H^n\operatorname{Hom}(P_i[0],L)$ is injective.
The native canonical reader and its proved naturality supply the criterion.

Source: derived here. -/
lemma homologyMap_mono_iff_projective_quotients_injective (a : K ⟶ L)
    {ι : Type uI} (P : ι → C) [∀ i, Projective (P i)]
    (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    Mono (HomologicalComplex.homologyMap a n) ↔ ∀ i, Function.Injective
      (CohomologyClass.postcompAddHom a :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n →
          CohomologyClass _ L n) := by
  constructor
  · intro hmono i x y hxy
    letI := hmono
    apply (projectiveHomologyReader (P i) K n).injective
    have h := congrArg (projectiveHomologyReader (P i) L n) hxy
    simp only [projectiveHomologyReader_complex_naturality] at h
    exact (cancel_mono (HomologicalComplex.homologyMap a n)).1 h
  · intro h
    apply (hP.mono_iff (HomologicalComplex.homologyMap a n)).2
    intro Q hQ f g hfg
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff P Q).1 hQ
    have he : CohomologyClass.postcompAddHom a
          ((projectiveHomologyReader (P i) K n).symm f) =
        CohomologyClass.postcompAddHom a ((projectiveHomologyReader (P i) K n).symm g) := by
      apply (projectiveHomologyReader (P i) L n).injective
      simp only [projectiveHomologyReader_complex_naturality, AddEquiv.apply_symm_apply]
      exact hfg
    exact (projectiveHomologyReader (P i) K n).symm.injective (h i he)

/-- **The same projective family detects epi of the original native homology map.**
Fix abelian $C$ with independent object/Hom worlds, an indexed separating
projective family $P_i$, integer complexes $K,L$, integer $n$ and original map $a$.
Then $H^n(a)$ is epi if and only if all original quotient maps $a_*$ are surjective.
Projectivity lifts along the actual homology map; in the reverse direction native
cokernel projection and separation force its actual cokernel to be zero.

Source: derived here. -/
lemma homologyMap_epi_iff_projective_quotients_surjective (a : K ⟶ L)
    {ι : Type uI} (P : ι → C) [∀ i, Projective (P i)]
    (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    Epi (HomologicalComplex.homologyMap a n) ↔ ∀ i, Function.Surjective
      (CohomologyClass.postcompAddHom a :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n →
          CohomologyClass _ L n) := by
  constructor
  · intro hepi i y
    letI := hepi
    let f := Projective.factorThru (projectiveHomologyReader (P i) L n y)
      (HomologicalComplex.homologyMap a n)
    refine ⟨(projectiveHomologyReader (P i) K n).symm f, ?_⟩
    apply (projectiveHomologyReader (P i) L n).injective
    rw [projectiveHomologyReader_complex_naturality, AddEquiv.apply_symm_apply]
    exact Projective.factorThru_comp (projectiveHomologyReader (P i) L n y)
      (HomologicalComplex.homologyMap a n)
  · intro h
    apply (Preadditive.epi_iff_isZero_cokernel (HomologicalComplex.homologyMap a n)).2
    rw [IsZero.iff_id_eq_zero]
    apply hP (𝟙 (cokernel (HomologicalComplex.homologyMap a n))) 0
    intro Q hQ q
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff P Q).1 hQ
    simp only [Category.comp_id, comp_zero]
    let f := Projective.factorThru q (cokernel.π (HomologicalComplex.homologyMap a n))
    obtain ⟨x, hx⟩ := h i ((projectiveHomologyReader (P i) L n).symm f)
    have he : projectiveHomologyReader (P i) K n x ≫
        HomologicalComplex.homologyMap a n = f := by
      have e := congrArg (projectiveHomologyReader (P i) L n) hx
      simpa only [projectiveHomologyReader_complex_naturality, AddEquiv.apply_symm_apply] using e
    rw [← Projective.factorThru_comp q (cokernel.π (HomologicalComplex.homologyMap a n)),
      ← he, Category.assoc, cokernel.condition, comp_zero]

/-- **The original native homology map is an iso exactly when the projective quotient tests
are bijective.**
Fix abelian $C$, indexed separating projective family $P_i$, original integer
complexes $K,L$, degree $n$ and complex map $a:K\to L$.
The actual map $H^n(a)$ is an isomorphism if and only if every original quotient map
$a_*:H^n\operatorname{Hom}(P_i[0],K)\to H^n\operatorname{Hom}(P_i[0],L)$ is bijective.
No zero-differential, derived-category or expected comparison hypothesis is imposed.

Source: derived here. -/
lemma homologyMap_isIso_iff_projective_quotients_bijective (a : K ⟶ L)
    {ι : Type uI} (P : ι → C) [∀ i, Projective (P i)]
    (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    IsIso (HomologicalComplex.homologyMap a n) ↔ ∀ i, Function.Bijective
      (CohomologyClass.postcompAddHom a :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n →
          CohomologyClass _ L n) := by
  rw [isIso_iff_mono_and_epi,
    homologyMap_mono_iff_projective_quotients_injective a P hP,
    homologyMap_epi_iff_projective_quotients_surjective a P hP]
  constructor
  · rintro ⟨hi, hs⟩ i
    exact ⟨hi i, hs i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

/-- **Quasi-isomorphisms are detected in all degrees by projective-source quotient bijections.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, an indexed separating
projective family $P_i$, integer complexes $K,L$ and original map $a:K\to L$.
Then $a$ is a native quasi-isomorphism if and only if all quotient maps
$a_*:H^n\operatorname{Hom}(P_i[0],K)\to H^n\operatorname{Hom}(P_i[0],L)$
are bijective, for every $n\in\mathbb Z$ and every $i$.
No vanishing or zero-differential hypothesis is imposed on either complex.

Source: derived here. -/
lemma quasiIso_iff_projective_quotients_bijective (a : K ⟶ L)
    {ι : Type uI} (P : ι → C) [∀ i, Projective (P i)]
    (hP : ObjectProperty.IsSeparating (.ofObj P)) :
    QuasiIso a ↔ ∀ (n : ℤ) (i : ι), Function.Bijective
      (CohomologyClass.postcompAddHom a :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj (P i)) K n →
          CohomologyClass _ L n) := by
  constructor
  · intro h n
    letI := h
    exact (homologyMap_isIso_iff_projective_quotients_bijective (n := n) a P hP).1
      (by infer_instance)
  · intro h
    apply (quasiIso_iff a).2
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap a n).2
    exact (homologyMap_isIso_iff_projective_quotients_bijective (n := n) a P hP).2 (h n)

end CochainComplex.HomComplex
