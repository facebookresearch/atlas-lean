/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyReader
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCoefficientMaps

/-!
# Original complex-map and source-coefficient naturality of the projective reader

The canonical projective-source quotient reader retains the actual native cycle
lift. Its naturality follows from the original cycles map and homology projection,
and from precomposition of the original cycle. No reader compatibility equation
is assumed, and all complex morphisms and integer indices are retained.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {P P' : C} [Projective P] {K L : CochainComplex C ℤ} {n : ℤ}

/-- **The canonical projective-source quotient reader is natural in the original complex map.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, projective $P$, integer
complexes $K,L$, $n\in\mathbb Z$, original complex morphism $a:K\to L$ and
$x\in H^n\operatorname{Hom}(P[0],K)$. The earned native postcomposition map
satisfies $\rho_{P,L,n}(a_*x)=\rho_{P,K,n}(x);H^n(a)$.
Here $\rho$ is the canonical native composite and $H^n(a)$ the original homology map.

Source: derived here. -/
lemma projectiveHomologyReader_complex_naturality (a : K ⟶ L)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    projectiveHomologyReader P L n (CohomologyClass.postcompAddHom a x) =
      projectiveHomologyReader P K n x ≫ HomologicalComplex.homologyMap a n := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [CohomologyClass.postcompAddHom_mk,
    ← Cocycle.fromSingleMk_postcomp f (zero_add n) (n + 1) rfl hf a,
    projectiveHomologyReader_fromSingle, projectiveHomologyReader_fromSingle]
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  symm
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality a n,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap f (n + 1) hk hf a]

/-- **The canonical projective reader retains an original coefficient between projective sources.**
Fix abelian $C$ with independent object/Hom worlds, projective $P,P'$,
integer complex $K$, $n\in\mathbb Z$, original coefficient $b:P'\to P$ and
$x\in H^n\operatorname{Hom}(P[0],K)$. The native source quotient map obeys
$\rho_{P',K,n}(b[0]^*x)=b;\rho_{P,K,n}(x)$.
Both source objects are actual projectives; no exact-functor image is assumed projective.

Source: derived here. -/
lemma projectiveHomologyReader_source_naturality [Projective P'] (b : P' ⟶ P)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    projectiveHomologyReader P' K n
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map b) x) =
      b ≫ projectiveHomologyReader P K n x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [CohomologyClass.precompAddHom_mk,
    ← Cocycle.fromSingleMk_precomp b f (zero_add n) (n + 1) rfl hf,
    projectiveHomologyReader_fromSingle, projectiveHomologyReader_fromSingle]
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  rw [← HomologicalComplex.comp_liftCycles f (n + 1) hk hf b, Category.assoc]

/-- **The two original coefficient directions form the projective homology-reader rectangle.**
For abelian $C$, projective $P,P'$, integer complexes $K,L$, integer degree $n$,
$b:P'\to P$, $a:K\to L$ and $x\in H^n\operatorname{Hom}(P[0],K)$,
$\rho_{P',L,n}(a_*(b[0]^*x))=(b;\rho_{P,K,n}x);H^n(a)$.
The actual original source coefficient and complex morphism determine the rectangle.

Source: derived here. -/
lemma projectiveHomologyReader_source_complex_rectangle [Projective P']
    (b : P' ⟶ P) (a : K ⟶ L)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    projectiveHomologyReader P' L n
        (CohomologyClass.postcompAddHom a
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map b) x)) =
      (b ≫ projectiveHomologyReader P K n x) ≫ HomologicalComplex.homologyMap a n := by
  rw [projectiveHomologyReader_complex_naturality, projectiveHomologyReader_source_naturality]

end CochainComplex.HomComplex
