/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SignedCohomologyTargetShift
public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyComparison
public import MathlibExt.Algebra.Homology.HomComplex.HomologyRepresentatives
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Original single-source homology comparison and native target shifts

The actual arbitrary-source comparison retains its cycle lift and homology
projection. The native shifted-cycle formula therefore identifies its target shift
with the original comparison, through the native homology-shift isomorphism.
The quotient right-unshift map also agrees with the existing public single-Hom
homology-shift isomorphism; this comparison reuses that isomorphism directly.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {D : Type u} [Category.{v} D] [Abelian D]

private lemma singleSource_rightUnshift_component (P : D) (K : CochainComplex D ℤ)
    (a n : ℤ) (f : P ⟶ (K⟦a⟧).X n) (hf : f ≫ (K⟦a⟧).d n (n + 1) = 0) :
    Cochain.fromSingleEquiv (zero_add (n + a))
        ((Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf).rightUnshift (n + a) rfl :
          Cochain ((CochainComplex.singleFunctor D 0).obj P) K (n + a)) =
      f ≫ (K.shiftFunctorObjXIso a n (n + a) rfl).hom := by
  rw [Cocycle.rightUnshift_coe]
  change (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P).inv ≫
      ((Cochain.fromSingleMk f (zero_add n)).rightUnshift (n + a) rfl).v
        0 (n + a) (zero_add (n + a)) = _
  rw [Cochain.rightUnshift_v _ (n + a) rfl 0 (n + a) (zero_add (n + a)) n (zero_add n),
    Cochain.fromSingleMk_v]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **The arbitrary-source comparison retains the actual native homology target shift.**
Fix abelian $D:\mathrm{Type}\,u$ with Hom world $v$, arbitrary $P\in D$,
integer complex $K$, integers $a,n$ and
$y\in H^n\operatorname{Hom}(P[0],K[a])$. Let $U_a$ be the actual signed-boundary
quotient right-unshift map and let
$s_{a,n}:H^n(K[a])\cong H^{n+a}(K)$ be the native homology-functor shift isomorphism.
Then $\sigma_{P,K[a],n}(y);s_{a,n}=\sigma_{P,K,n+a}(U_a y)$.
The native shifted cycle/projection formula earns the equality for arbitrary sources.

Source: derived here. -/
lemma singleSourceHomologyComparison_rightUnshift (P : D) (K : CochainComplex D ℤ)
    (a n : ℤ)
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj P) (K⟦a⟧) n) :
    singleSourceHomologyComparison P (K⟦a⟧) n y ≫
        ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
          (by omega)).hom.app K =
      singleSourceHomologyComparison P K (n + a)
        (CohomologyClass.rightUnshiftAddHom rfl y) := by
  obtain ⟨z, rfl⟩ := y.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [CohomologyClass.rightUnshiftAddHom_mk, singleSourceHomologyComparison_fromSingle]
  obtain ⟨g, hg, hzg⟩ := Cocycle.fromSingleMk_surjective
    ((Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf).rightUnshift (n + a) rfl)
    (n + a) (zero_add (n + a)) ((n + a) + 1) rfl
  have hcomponent : g = f ≫ (K.shiftFunctorObjXIso a n (n + a) rfl).hom := by
    have h := congrArg (fun z :
      Cocycle ((CochainComplex.singleFunctor D 0).obj P) K (n + a) =>
        Cochain.fromSingleEquiv (zero_add (n + a)) (z : Cochain _ _ (n + a))) hzg
    simpa only [Cocycle.fromSingleMk_coe, Cochain.fromSingleEquiv_fromSingleMk,
      singleSource_rightUnshift_component] using h
  rw [← hzg, singleSourceHomologyComparison_fromSingle]
  subst g
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  have hk' : (ComplexShape.up ℤ).next (n + a) = (n + a) + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change (n + a) + 1 = (n + a) + 1; rfl)
  have hs := CochainComplex.liftCycles_shift_homologyπ K f (n + 1) hk hf
    (n + a) (by omega) ((n + a) + 1) hk'
  rw [hs]
  simp only [Category.assoc, NatIso.inv_hom_id_app, Category.comp_id]

/-- **The original right-shifted class has the same native homology value after target comparison.**
For abelian $D$ with independent $u,v$, arbitrary $P$, integer complex $K$,
$a,n\in\mathbb Z$ and $x\in H^{n+a}\operatorname{Hom}(P[0],K)$,
let $S_a x$ be the actual quotient right shift into $K[a]$ and
$s_{a,n}:H^n(K[a])\cong H^{n+a}(K)$ the native homology shift.
Then $\sigma_{P,K[a],n}(S_a x);s_{a,n}=\sigma_{P,K,n+a}(x)$.
The signed primitive descent and its native inverse law are retained.

Source: derived here. -/
lemma singleSourceHomologyComparison_rightShift (P : D) (K : CochainComplex D ℤ)
    (a n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor D 0).obj P) K (n + a)) :
    singleSourceHomologyComparison P (K⟦a⟧) n
        (CohomologyClass.rightShiftAddHom a n rfl x) ≫
        ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
          (by omega)).hom.app K =
      singleSourceHomologyComparison P K (n + a) x := by
  rw [singleSourceHomologyComparison_rightUnshift, CohomologyClass.rightUnshift_rightShift]

/-- **The actual quotient unshift agrees with the existing public single-Hom shift isomorphism.**
Fix abelian $D:\mathrm{Type}\,u$ with Hom world $v$, arbitrary $P$, integer
complex $K$, $a,n\in\mathbb Z$ and $y\in H^n\operatorname{Hom}(P[0],K[a])$.
Write $\mu$ for the native Hom-complex homology/cohomology additive equivalence and
$\chi_{a,n}$ for the existing `DerivedCoyoneda.homSingleShiftHomologyIso`.
Then $\mu_{K,n+a}(\chi_{a,n}(\mu_{K[a],n}^{-1}y))=U_a y$.
Its original cocycle characteristic identifies the native shift, without another Iso factory.

Source: derived here. -/
lemma rightUnshiftAddHom_canonical_singleHomShift (P : D) (K : CochainComplex D ℤ)
    (a n : ℤ)
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj P) (K⟦a⟧) n) :
    homologyAddEquiv ((CochainComplex.singleFunctor D 0).obj P) K (n + a)
        ((CategoryTheory.DerivedCoyoneda.homSingleShiftHomologyIso P K a n).hom
          ((homologyAddEquiv ((CochainComplex.singleFunctor D 0).obj P) (K⟦a⟧) n).symm y)) =
      CohomologyClass.rightUnshiftAddHom rfl y := by
  obtain ⟨z, rfl⟩ := y.mk_surjective
  have hz : (homologyAddEquiv ((CochainComplex.singleFunctor D 0).obj P) (K⟦a⟧) n).symm
      (CohomologyClass.mk z) = cocycleClassMap _ (K⟦a⟧) n z := by
    apply (homologyAddEquiv ((CochainComplex.singleFunctor D 0).obj P) (K⟦a⟧) n).injective
    rw [AddEquiv.apply_symm_apply, homologyAddEquiv_cocycleClassMap]
  rw [hz, CategoryTheory.DerivedCoyoneda.homSingleShiftHomologyIso_cocycleClassMap,
    homologyAddEquiv_cocycleClassMap, CohomologyClass.rightUnshiftAddHom_mk]

end CochainComplex.HomComplex
