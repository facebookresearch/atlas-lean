/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyComparison
public import MathlibExt.Algebra.Homology.HomComplex.MappedCohomologyQuotient
public import Mathlib.Algebra.Homology.Additive

/-!
# Actual mapped single-source cycles under an arbitrary additive coefficient

Native single-complex comparison turns the actual mapped cocycle into the
single-source cocycle of the original mapped component. The calculation uses
native cochain evaluation and the inverse comparison in degree zero. Its quotient
form gives the original arbitrary-source homology comparison its mapped-cycle
characteristic, without an exactness or projective-image hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : C ⥤ D) [Φ.Additive] {P : C} {K : CochainComplex C ℤ} {n : ℤ}

/-- **Native inverse single comparison retains the actual mapped cocycle component.**
Fix preadditive $C:\mathrm{Type}\,u_C$ with Hom world $v_C$ and a zero object,
abelian $D:\mathrm{Type}\,u_D$ with Hom world $v_D$, additive $\Phi:C\to D$,
$P\in C$, integer complex $K$, $n\in\mathbb Z$ and $f:P\to K^n$ with $f;d=0$.
Let $z_f$ be the actual native single-source cocycle and
$\chi_\Phi:\Phi(P[0])\cong\Phi(P)[0]$ the native single-complex comparison.
Then $(\Phi_*z_f)\circ\chi_\Phi^{-1}=z_{\Phi(f)}$ as actual degree-$n$ cocycles.
Its mapped cycle equation is earned from $\Phi(f);\Phi(d)=\Phi(f;d)=0$.

Source: derived here. -/
lemma mappedSingleCocycle_native_component (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    (Cocycle.mapFunctor Φ (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)).precomp
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P) =
      Cocycle.fromSingleMk (K := (Φ.mapHomologicalComplex (.up ℤ)).obj K) (Φ.map f)
        (zero_add n) (n + 1) rfl
        (by change Φ.map f ≫ Φ.map (K.d n (n + 1)) = 0
            rw [← Φ.map_comp, hf, Φ.map_zero]) := by
  apply Cocycle.ext
  apply (Cochain.fromSingleEquiv (zero_add n)).injective
  rw [Cochain.fromSingleEquiv_fromSingleMk]
  change (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (Φ.obj P)).inv ≫
      ((Cochain.ofHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)).comp
        ((Cochain.fromSingleMk f (zero_add n)).map Φ) (zero_add n)).v 0 n (zero_add n) =
      Φ.map f
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.map_v,
    Cochain.fromSingleMk_v, HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Φ.map_comp, Iso.inv_hom_id_assoc]

/-- **The original mapped single-source class has its actual quotient representative.**
For preadditive $C$ with zero object and independent $u_C,v_C$, abelian $D$ with
independent $u_D,v_D$, additive $\Phi:C\to D$, $P\in C$, integer complex $K$,
$n\in\mathbb Z$ and $f:P\to K^n$ with $f;d=0$, let $\chi_\Phi$ be the native
$\Phi(P[0])\cong\Phi(P)[0]$ comparison. Then
$(\chi_\Phi^{-1})^*(\Phi_*[f])=[\Phi(f)]$ in
$H^n\operatorname{Hom}(\Phi(P)[0],\Phi(K))$.
The representative is the earned mapped cycle, without any chosen homology chart.

Source: derived here. -/
lemma mappedSingleClass_native_representative (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom Φ
          (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf))) =
      CohomologyClass.mk
        (Cocycle.fromSingleMk (K := (Φ.mapHomologicalComplex (.up ℤ)).obj K) (Φ.map f)
          (zero_add n) (n + 1) rfl
          (by change Φ.map f ≫ Φ.map (K.d n (n + 1)) = 0
              rw [← Φ.map_comp, hf, Φ.map_zero])) := by
  rw [CohomologyClass.mapFunctorAddHom_mk, CohomologyClass.precompAddHom_mk,
    mappedSingleCocycle_native_component]

/-- **The arbitrary-source homology comparison retains the original mapped cycle and projection.**
Fix preadditive $C:\mathrm{Type}\,u_C$ with Hom world $v_C$ and zero object,
abelian $D:\mathrm{Type}\,u_D$ with Hom world $v_D$, additive $\Phi:C\to D$,
$P\in C$, integer complex $K$, $n\in\mathbb Z$ and $f:P\to K^n$ with $f;d=0$.
Write $\zeta_\Phi[f]=(\chi_\Phi^{-1})^*(\Phi_*[f])$ for the original native
single-complex comparison and quotient maps. Then
$\sigma_{\Phi P,\Phi K,n}(\zeta_\Phi[f])
=\operatorname{liftCycles}(\Phi f);\pi_{\Phi K,n}:\Phi P\to H^n(\Phi K)$.
No projectivity of $\Phi P$ or exactness of $\Phi$ is required.

Source: derived here. -/
lemma singleSourceHomologyComparison_mapped_cycle (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ
            (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)))) =
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K).liftCycles (Φ.map f) (n + 1)
        ((ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl))
        (by change Φ.map f ≫ Φ.map (K.d n (n + 1)) = 0
            rw [← Φ.map_comp, hf, Φ.map_zero]) ≫
          ((Φ.mapHomologicalComplex (.up ℤ)).obj K).homologyπ n := by
  rw [mappedSingleClass_native_representative, singleSourceHomologyComparison_fromSingle]

end CochainComplex.HomComplex
