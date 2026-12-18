/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import MathlibExt.Algebra.Homology.HomComplex.MappedQuotientNaturality

/-!
# Actual coefficient readout naturality under additive coefficients

The native normalized mapped-class formulas commute with the original source and
complex maps. The existing arbitrary-source homology comparison and coefficient
rectangle therefore give readout naturality under additive coefficients. This
proof does not require an exact target coefficient or projectivity of the original
or mapped source, and retains the same original and coefficient maps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

private lemma class_precomp_precomp {E : Type uE} [Category.{vE} E] [Abelian E]
    {A B K L : CochainComplex E ℤ} (a : A ⟶ B) (b : B ⟶ K) (n : ℤ)
    (x : CohomologyClass K L n) :
    CohomologyClass.precompAddHom a (CohomologyClass.precompAddHom b x) =
      CohomologyClass.precompAddHom (a ≫ b) x := by
  apply (CohomologyClass.toHom_bijective _ _ _).1
  simp only [CohomologyClass.toHom_precompAddHom, Functor.map_comp, Category.assoc]

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : C ⥤ D) [Φ.Additive]

private lemma normalized_mapped_class_postcomp {P : C} {K L : CochainComplex C ℤ}
    (q : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom Φ (CohomologyClass.postcompAddHom q x)) =
      CohomologyClass.postcompAddHom ((Φ.mapHomologicalComplex (.up ℤ)).map q)
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) := by
  rw [CohomologyClass.mapFunctorAddHom_postcomp]
  exact (CohomologyClass.precomp_postcomp_rectangle _ _ _).symm

private lemma normalized_mapped_class_precomp {P P' : C} (g : P' ⟶ P)
    (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P')
        (CohomologyClass.mapFunctorAddHom Φ
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) =
      CohomologyClass.precompAddHom ((CochainComplex.singleFunctor D 0).map (Φ.map g))
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) := by
  have h := (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.naturality g
  change (CochainComplex.singleFunctor D 0).map (Φ.map g) ≫
      (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P =
    (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P' ≫
      (Φ.mapHomologicalComplex (.up ℤ)).map ((CochainComplex.singleFunctor C 0).map g) at h
  rw [CohomologyClass.mapFunctorAddHom_precomp, class_precomp_precomp,
    ← h, ← class_precomp_precomp]

variable (Ψ : C ⥤ D) [Ψ.Additive] (τ : Φ ⟶ Ψ)

/-- **Additive coefficients retain the actual original-complex readout square.**
Fix abelian $C,D$ with independent object and Hom worlds, additive $\Phi,\Psi$,
native $\tau:\Phi\to\Psi$, arbitrary original $P$, integer complexes $K,L$,
$q:K\to L$, $n\in\mathbb Z$ and original class $x$.
Then $r_{\tau,P,K,n}(x);H^n(\Psi q)=r_{\tau,P,L,n}(q_*x)$.
The existing normalized mapped-class and arbitrary-source homology comparison
prove the equation; no exactness or projectivity assumption is needed.

Source: derived here. -/
lemma coefficientHomologyReadout_complex_naturality_additive (P : C)
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n =
      coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) := by
  change (singleSourceHomologyComparison (Φ.obj P)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom Φ x)) ≫
      HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n) ≫ _ = _
  rw [singleSourceHomologyComparison_mapped_natTrans, Category.assoc,
    ← singleSourceHomologyComparison_complex_naturality,
    ← normalized_mapped_class_postcomp]
  exact (singleSourceHomologyComparison_mapped_natTrans Φ Ψ P L n τ
    (CohomologyClass.postcompAddHom q x)).symm

/-- **Additive coefficients retain the actual arbitrary-source readout square.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native
$\tau:\Phi\to\Psi$, arbitrary original $P',P$, $g:P'\to P$, integer
complex $K$, $n\in\mathbb Z$ and original $x$,
$r_{\tau,P',K,n}(g^*x)=\Phi(g);r_{\tau,P,K,n}(x)$.
Naturality of the native single-complex comparison gives the normalized class
formula, and the arbitrary-source homology comparison gives the actual square.

Source: derived here. -/
lemma coefficientHomologyReadout_source_naturality_additive {P P' : C}
    (g : P' ⟶ P) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P' K n
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x) =
      Φ.map g ≫ coefficientHomologyReadout Φ Ψ τ P K n x := by
  change singleSourceHomologyComparison (Φ.obj P')
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P')
        (CohomologyClass.mapFunctorAddHom Φ
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x))) ≫ _ = _
  rw [normalized_mapped_class_precomp, singleSourceHomologyComparison_source_naturality,
    Category.assoc]

/-- **Additive coefficients retain the original mixed source-complex rectangle.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native
$\tau$, arbitrary original $P',P$, $g:P'\to P$, integer complexes $K,L$,
$q:K\to L$, $n\in\mathbb Z$ and original class $x$.
Then $r_{P',L}(q_*g^*x)=(\Phi(g);r_{P,K}(x));H^n(\Psi q)$.
The two preceding actual naturality equations retain the original maps without
exactness, fullness or original/mapped-source projectivity.

Source: derived here. -/
lemma coefficientHomologyReadout_source_complex_additive {P P' : C}
    (g : P' ⟶ P) {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P' L n
        (CohomologyClass.postcompAddHom q
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) =
      (Φ.map g ≫ coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n := by
  rw [← coefficientHomologyReadout_complex_naturality_additive,
    coefficientHomologyReadout_source_naturality_additive]

end CochainComplex.HomComplex
