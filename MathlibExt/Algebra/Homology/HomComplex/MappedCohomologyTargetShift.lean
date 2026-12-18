/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SignedCohomologyTargetShift
public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyShiftCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomComplex.MappedCohomologyQuotient
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCoefficientMaps

/-!
# Actual mapped target shifts and the original homology readout

Native cochain right shift and additive functor mapping agree after the existing
functor/shift comparison. Degree components of that comparison are identities,
so the statement is an actual original component equality. Its signed boundary
descent gives quotient compatibility. Single-source normalization then identifies
the shifted mapped homology readout with the original degree readout.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : C ⥤ D) [Φ.Additive]

private lemma mappedCocycle_rightShift {K L : CochainComplex C ℤ} {n : ℤ}
    (a n' : ℤ) (hn : n' + a = n) (z : Cocycle K L n) :
    (Cocycle.mapFunctor Φ (z.rightShift a n' hn)).postcomp
        (((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L) =
      (Cocycle.mapFunctor Φ z).rightShift a n' hn := by
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  have hp : p + n = q + a := by omega
  change ((((z : Cochain K L n).rightShift a n' hn).map Φ).comp
      (Cochain.ofHom (((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L))
      (add_zero n')).v p q hpq =
    (((z : Cochain K L n).map Φ).rightShift a n' hn).v p q hpq
  rw [Cochain.comp_v _ _ (add_zero n') p q q hpq (add_zero q), Cochain.ofHom_v,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, Category.comp_id,
    Cochain.map_v, Cochain.rightShift_v _ a n' hn p q hpq (q + a) hp,
    Cochain.rightShift_v _ a n' hn p q hpq (q + a) hp, Cochain.map_v]
  have hL : (L.shiftFunctorObjXIso a q (q + a) rfl).inv = 𝟙 _ := rfl
  have hD : (((Φ.mapHomologicalComplex (.up ℤ)).obj L).shiftFunctorObjXIso
      a q (q + a) rfl).inv = 𝟙 _ := rfl
  rw [hL, hD, Category.comp_id, Category.comp_id]

private lemma rightShift_precomp_cocycle {K K' L : CochainComplex D ℤ} {n : ℤ}
    (a n' : ℤ) (hn : n' + a = n) (f : K' ⟶ K) (z : Cocycle K L n) :
    (z.precomp f).rightShift a n' hn = (z.rightShift a n' hn).precomp f := by
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  have hp : p + n = q + a := by omega
  change (((Cochain.ofHom f).comp (z : Cochain K L n) (zero_add n)).rightShift
      a n' hn).v p q hpq =
    ((Cochain.ofHom f).comp ((z : Cochain K L n).rightShift a n' hn)
      (zero_add n')).v p q hpq
  rw [Cochain.rightShift_v _ a n' hn p q hpq (q + a) hp,
    Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.rightShift_v _ a n' hn p q hpq (q + a) hp, Category.assoc]

/-- **The actual mapped quotient right shift agrees after native functor/shift commutation.**
Fix preadditive $C:\mathrm{Type}\,u_C$ with Hom world $v_C$ and zero object,
abelian $D:\mathrm{Type}\,u_D$ with Hom world $v_D$, additive $\Phi:C\to D$,
integer complexes $K,L$, integers $n,a,n'$ with $n'+a=n$ and
$x\in H^n\operatorname{Hom}(K,L)$. With native $c_\Phi:\Phi(L[a])\cong(\Phi L)[a]$,
$(c_\Phi)_*(\Phi_*(S_a x))=S_a(\Phi_*x)$ in the actual target-shifted quotient.
Native component identities and signed boundary descent determine this equality.

Source: derived here. -/
lemma mapFunctorAddHom_rightShift {K L : CochainComplex C ℤ} {n : ℤ}
    (a n' : ℤ) (hn : n' + a = n) (x : CohomologyClass K L n) :
    CohomologyClass.postcompAddHom
        (((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app L)
        (CohomologyClass.mapFunctorAddHom Φ (CohomologyClass.rightShiftAddHom a n' hn x)) =
      CohomologyClass.rightShiftAddHom a n' hn (CohomologyClass.mapFunctorAddHom Φ x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [CohomologyClass.rightShiftAddHom_mk, CohomologyClass.mapFunctorAddHom_mk,
    CohomologyClass.postcompAddHom_mk, mappedCocycle_rightShift]

/-- **An actual source-complex coefficient commutes with the signed quotient target shift.**
For abelian $D$ with independent object/Hom worlds, integer complexes $K,K',L$,
integers $n,a,n'$ with $n'+a=n$, $f:K'\to K$ and
$x\in H^n\operatorname{Hom}(K,L)$, one has $S_a(f^*x)=f^*(S_a x)$.
The actual source map and target shift use their native cocycle components.

Source: derived here. -/
lemma rightShiftAddHom_precomp {K K' L : CochainComplex D ℤ} {n : ℤ}
    (a n' : ℤ) (hn : n' + a = n) (f : K' ⟶ K) (x : CohomologyClass K L n) :
    CohomologyClass.rightShiftAddHom a n' hn (CohomologyClass.precompAddHom f x) =
      CohomologyClass.precompAddHom f (CohomologyClass.rightShiftAddHom a n' hn x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [CohomologyClass.precompAddHom_mk, CohomologyClass.rightShiftAddHom_mk,
    rightShift_precomp_cocycle]

/-- **The normalized mapped original single-source class retains its actual target shift.**
Fix preadditive $C$ with zero object and independent worlds, abelian $D$ with
independent worlds, additive $\Phi:C\to D$, $P\in C$, integer complex $K$,
$a,n\in\mathbb Z$ and $x\in H^{n+a}\operatorname{Hom}(P[0],K)$.
For native single comparison $\chi_\Phi$ and target-shift comparison $c_\Phi$,
$(c_\Phi)_*((\chi_\Phi^{-1})^*(\Phi_*S_a x))
=S_a((\chi_\Phi^{-1})^*(\Phi_*x))$.
Every source adapter and signed quotient map is the original native map.

Source: derived here. -/
lemma mappedSingleClass_rightShift (P : C) (K : CochainComplex C ℤ) (a n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K (n + a)) :
    CohomologyClass.postcompAddHom
        (((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app K)
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ (CohomologyClass.rightShiftAddHom a n rfl x))) =
      CohomologyClass.rightShiftAddHom a n rfl
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) := by
  rw [CohomologyClass.precomp_postcomp_rectangle, mapFunctorAddHom_rightShift,
    ← rightShiftAddHom_precomp]

/-- **The actual mapped and shifted homology readout equals its original degree readout.**
For preadditive $C$ with zero object and independent worlds, abelian $D$ with
independent worlds, additive $\Phi:C\to D$, $P\in C$, integer complex $K$,
$a,n\in\mathbb Z$ and original $x\in H^{n+a}\operatorname{Hom}(P[0],K)$,
transport $\sigma_{\Phi P,\Phi(K[a]),n}(\zeta_\Phi S_a x)$ by the native
$H^n(c_\Phi);s_\Phi$. The result is exactly $\sigma_{\Phi P,\Phi K,n+a}(\zeta_\Phi x)$.
The native cochain component identity proves the normalization without an assumed square.

Source: derived here. -/
lemma singleSourceHomologyComparison_mapped_rightShift (P : C) (K : CochainComplex C ℤ)
    (a n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K (n + a)) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj (K⟦a⟧)) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ (CohomologyClass.rightShiftAddHom a n rfl x))) ≫
        HomologicalComplex.homologyMap
          (((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app K) n ≫
        ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
          (by omega)).hom.app ((Φ.mapHomologicalComplex (.up ℤ)).obj K) =
      singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) (n + a)
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) := by
  rw [singleSourceHomologyComparison_shifted_mapped_representative,
    mappedSingleClass_rightShift, CohomologyClass.rightUnshift_rightShift]

end CochainComplex.HomComplex
