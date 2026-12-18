/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveQuotientHomologyDetection
public import MathlibExt.Algebra.Homology.HomComplex.MappedQuotientNaturality

/-!
# Original projective-source obstructions under an additive coefficient functor

The actual mapped quotient and original single-complex comparisons define a
coefficient test on projective-source classes. Exactness of the original complex
annihilates this test without requiring exactness of the coefficient functor.
A genuine nonzero target projective-source class is therefore outside its image.
Exact functors preserve the original exactness and rule out such an obstruction.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : C ⥤ D) [Φ.Additive]
  {K : CochainComplex C ℤ} {n : ℤ}

/-- **An exact original complex has zero actual mapped projective coefficient test.**
Fix abelian $C,D$ with independent object/Hom worlds, additive $\Phi:C\to D$,
integer complex $K$ exact at $n\in\mathbb Z$, a projective $P\in C$, an object
$Q\in D$ and an actual coefficient $a:Q\to\Phi P$. For native quotient class
$x\in H^n\operatorname{Hom}(P[0],K)$, the original test is
$a[0]^*((\chi_P^{-1})^*(H^n_\Phi x))=0$. Here $\chi_P$ is the actual native
single-complex comparison and $H^n_\Phi$ is earned by incoming-boundary descent.

Source: derived here. -/
lemma projective_coefficient_test_eq_zero (P : C) [Projective P] (Q : D)
    (a : Q ⟶ Φ.obj P) (hK : K.ExactAt n)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    CohomologyClass.precompAddHom ((CochainComplex.singleFunctor D 0).map a)
        (CohomologyClass.precompAddHom ((Φ.mapCochainComplexSingleFunctor 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) = 0 := by
  simp only [projective_fromSingle_quotient_eq_zero P hK x, map_zero]

/-- **A nonzero target class is not the image of an exact-source projective coefficient test.**
Fix abelian $C,D$, additive $\Phi:C\to D$, integer complex $K$ exact at $n$,
projective $P\in C$, object $Q\in D$ and actual coefficient $a:Q\to\Phi P$.
If a specified native class $y\in H^n\operatorname{Hom}(Q[0],\Phi K)$ is nonzero,
then $y$ is outside the image of
$x\mapsto a[0]^*((\chi_P^{-1})^*(H^n_\Phi x))$. Nonzeroness belongs to the
given original class; no desired comparison or surjectivity is assumed.

Source: derived here. -/
lemma projective_coefficient_test_not_surjective (P : C) [Projective P] (Q : D)
    (a : Q ⟶ Φ.obj P) (hK : K.ExactAt n)
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj Q)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n) (hy : y ≠ 0) :
    ¬ Function.Surjective (fun x :
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n =>
        CohomologyClass.precompAddHom ((CochainComplex.singleFunctor D 0).map a)
          (CohomologyClass.precompAddHom ((Φ.mapCochainComplexSingleFunctor 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Φ x))) := by
  intro h
  obtain ⟨x, hx⟩ := h y
  apply hy
  rw [← hx]
  exact projective_coefficient_test_eq_zero Φ P Q a hK x

/-- **A genuine target projective-source quotient class obstructs mapped exactness.**
Fix abelian $C,D$, additive $\Phi:C\to D$, integer complex $K$, $n\in\mathbb Z$
and a projective $Q\in D$. A specified nonzero native class
$y\in H^n\operatorname{Hom}(Q[0],\Phi K)$ proves that the actual mapped complex
$\Phi K$ is not exact at $n$, by the original incoming-primitive criterion.

Source: derived here. -/
lemma target_projective_class_obstructs_exactAt (Q : D) [Projective Q]
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj Q)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n) (hy : y ≠ 0) :
    ¬ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).ExactAt n := by
  intro h
  exact hy (projective_fromSingle_quotient_eq_zero Q h y)

/-- **An actual exact coefficient functor preserves original exactness at the given degree.**
Fix abelian $C,D$ with independent worlds and additive $\Phi:C\to D$ preserving
finite limits and finite colimits. For integer complex $K$ exact at $n$,
the native mapped short complex is exact, so the actual complex $\Phi K$ is
exact at $n$. No class-map surjectivity or derived-functor premise is used.

Source: derived here. -/
lemma exactFunctor_exactAt [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (hK : K.ExactAt n) : ((Φ.mapHomologicalComplex (.up ℤ)).obj K).ExactAt n := by
  change (K.sc n).Exact at hK
  change ((K.sc n).map Φ).Exact
  exact hK.map Φ

/-- **An exact coefficient functor annihilates every actual target projective-source class.**
For abelian $C,D$, additive exact $\Phi:C\to D$, integer complex $K$ exact at $n$
and projective $Q\in D$, every native class
$y\in H^n\operatorname{Hom}(Q[0],\Phi K)$ is zero. Source and target projective
generators may be chosen independently.

Source: derived here. -/
lemma exactFunctor_target_projective_quotient_eq_zero
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (Q : D) [Projective Q] (hK : K.ExactAt n)
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj Q)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n) : y = 0 :=
  projective_fromSingle_quotient_eq_zero Q (exactFunctor_exactAt Φ hK) y

/-- **A genuine target obstruction forces failure of finite-limit preservation.**
Fix abelian $C,D$, additive $\Phi:C\to D$ preserving finite colimits, integer
complex $K$ exact at $n$, and projective $Q\in D$. A specified nonzero native
class $y\in H^n\operatorname{Hom}(Q[0],\Phi K)$ implies that $\Phi$ does not
preserve finite limits. The original source exactness and actual target class
derive this conclusion; exactness of $\Phi$ is not assumed.

Source: derived here. -/
lemma target_projective_obstruction_not_preservesFiniteLimits [PreservesFiniteColimits Φ]
    (Q : D) [Projective Q] (hK : K.ExactAt n)
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj Q)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n) (hy : y ≠ 0) :
    ¬ PreservesFiniteLimits Φ := by
  intro h
  letI := h
  exact hy (exactFunctor_target_projective_quotient_eq_zero Φ Q hK y)

end CochainComplex.HomComplex
