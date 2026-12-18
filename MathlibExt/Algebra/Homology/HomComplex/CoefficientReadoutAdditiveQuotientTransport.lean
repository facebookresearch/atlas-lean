/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutAdditiveNaturality
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Native original-kernel quotient transport under additive coefficients

The actual additive source-complex rectangle preserves the readout kernel.
Native quotient descent therefore transports arbitrary original sources and
complexes without exactness or projectivity. Its actual class formula retains
identity, ordered composition and native homotopy independence.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)

/-- **Actual additive source-complex maps preserve the original readout kernel.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native
$\tau:\Phi\to\Psi$, arbitrary original $P',P$, $g:P'\to P$, integer
complexes $K,L$, $q:K\to L$, $n\in\mathbb Z$ and original $x$ with
$r_{P,K}(x)=0$. Then $r_{P',L}(q_*g^*x)=0$. The actual additive rectangle
preserves zero through the original maps without exactness or projectivity.

Source: derived here. -/
lemma coefficientReadout_additive_source_complex_kernel {P P' : C}
    (g : P' ⟶ P) {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n)
    (hx : coefficientHomologyReadout Φ Ψ τ P K n x = 0) :
    coefficientHomologyReadout Φ Ψ τ P' L n
      (CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) = 0 := by
  rw [coefficientHomologyReadout_source_complex_additive, hx, comp_zero, zero_comp]

/-- **The actual additive source-complex class map descends to native readout kernel quotients.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary original $P',P$, $g:P'\to P$, integer $K,L$, $q:K\to L$ and
$n\in\mathbb Z$, native quotient descent sends $[x]$ modulo $\ker r_{P,K}$
to $[q_*g^*x]$ modulo $\ker r_{P',L}$. The preceding actual kernel
preservation supplies descent without a projectivity or exactness hypothesis.

Source: derived here. -/
def coefficientReadout_additive_source_complex_quotient {P P' : C}
    (g : P' ⟶ P) {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker →+
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj P') L n ⧸
          (coefficientHomologyReadout Φ Ψ τ P' L n).ker :=
  QuotientAddGroup.lift (coefficientHomologyReadout Φ Ψ τ P K n).ker
    ((QuotientAddGroup.mk' (coefficientHomologyReadout Φ Ψ τ P' L n).ker).comp
      ((CohomologyClass.postcompAddHom q).comp
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g)))) (by
      intro x hx
      apply (QuotientAddGroup.eq_zero_iff _).2
      exact coefficientReadout_additive_source_complex_kernel Φ Ψ τ g q n x hx)

/-- **The additive quotient map retains the actual original class generator.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary original sources/maps $g:P'\to P$, $q:K\to L$, integer $n$ and
original $x$. The native quotient map sends $[x]$ to $[q_*g^*x]$.
This is the literal native lift formula for the actual source-complex class map.

Source: derived here. -/
lemma coefficientReadout_additive_source_complex_quotient_mk {P P' : C}
    (g : P' ⟶ P) {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientReadout_additive_source_complex_quotient Φ Ψ τ g q n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) := rfl

/-- **The native target kernel lift reads the actual additive source-complex rectangle.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary $P',P$, $g:P'\to P$, integer $K,L$, $q:K\to L$, $n\in\mathbb Z$
and original $x$, applying the native target kernel lift after the quotient map
gives $(\Phi(g);r_{P,K}(x));H^n(\Psi q)$.
The actual native quotient characteristic and additive rectangle prove the formula.

Source: derived here. -/
lemma coefficientReadout_additive_quotient_readout_mk {P P' : C}
    (g : P' ⟶ P) {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    QuotientAddGroup.kerLift (coefficientHomologyReadout Φ Ψ τ P' L n)
        (coefficientReadout_additive_source_complex_quotient Φ Ψ τ g q n
          (QuotientAddGroup.mk x)) =
      (Φ.map g ≫ coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n := by
  rw [coefficientReadout_additive_source_complex_quotient_mk, QuotientAddGroup.kerLift_mk]
  exact coefficientHomologyReadout_source_complex_additive Φ Ψ τ g q n x

/-- **The additive native kernel quotient retains original identities.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary original $P$, integer complex $K$ and $n\in\mathbb Z$.
The actual quotient map for $\mathrm{id}_P,\mathrm{id}_K$ is the identity.
The native injective kernel lift and its readout characteristic prove this without
exactness or projectivity.

Source: derived here. -/
lemma coefficientReadout_additive_quotient_id (P : C) (K : CochainComplex C ℤ) (n : ℤ) :
    coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) (𝟙 K) n =
      AddMonoidHom.id (CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
        (coefficientHomologyReadout Φ Ψ τ P K n).ker) := by
  apply AddMonoidHom.ext
  intro z
  apply QuotientAddGroup.kerLift_injective (coefficientHomologyReadout Φ Ψ τ P K n)
  refine Quotient.inductionOn z ?_
  intro x
  change QuotientAddGroup.kerLift (coefficientHomologyReadout Φ Ψ τ P K n)
    (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) (𝟙 K) n
      (QuotientAddGroup.mk x)) = _
  simp only [coefficientReadout_additive_quotient_readout_mk, QuotientAddGroup.kerLift_mk,
    Functor.map_id, HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]

/-- **The additive native kernel quotient retains ordered source-complex composition.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary original $P'',P',P$, $g_1:P'\to P$, $g_2:P''\to P'$, integer
complexes $K,L,M$, $q_1:K\to L$, $q_2:L\to M$ and $n\in\mathbb Z$,
the actual quotient maps compose to the map for $g_2;g_1$ and $q_1;q_2$.
Native kernel-lift injectivity and the actual additive readout rectangles retain
the contravariant source order and covariant complex order.

Source: derived here. -/
lemma coefficientReadout_additive_quotient_comp {P P' P'' : C}
    (g₁ : P' ⟶ P) (g₂ : P'' ⟶ P') {K L M : CochainComplex C ℤ}
    (q₁ : K ⟶ L) (q₂ : L ⟶ M) (n : ℤ) :
    (coefficientReadout_additive_source_complex_quotient Φ Ψ τ g₂ q₂ n).comp
        (coefficientReadout_additive_source_complex_quotient Φ Ψ τ g₁ q₁ n) =
      coefficientReadout_additive_source_complex_quotient Φ Ψ τ (g₂ ≫ g₁) (q₁ ≫ q₂) n := by
  apply AddMonoidHom.ext
  intro z
  apply QuotientAddGroup.kerLift_injective (coefficientHomologyReadout Φ Ψ τ P'' M n)
  refine Quotient.inductionOn z ?_
  intro x
  change QuotientAddGroup.kerLift (coefficientHomologyReadout Φ Ψ τ P'' M n)
    (coefficientReadout_additive_source_complex_quotient Φ Ψ τ g₂ q₂ n
      (coefficientReadout_additive_source_complex_quotient Φ Ψ τ g₁ q₁ n
        (QuotientAddGroup.mk x))) = _
  simp only [coefficientReadout_additive_source_complex_quotient_mk, QuotientAddGroup.kerLift_mk,
    coefficientHomologyReadout_source_complex_additive, Functor.map_comp,
    HomologicalComplex.homologyMap_comp, Category.assoc]

/-- **Actual original homotopies give the same additive native quotient map.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary original $P',P$, $g:P'\to P$, integer $K,L$, $q,q':K\to L$,
actual native $h:\operatorname{Homotopy}(q,q')$ and $n\in\mathbb Z$.
The actual quotient maps for $g,q$ and $g,q'$ are equal. Mapping the original
homotopy by additive $\Psi$ earns homology-map equality, and native kernel-lift
injectivity gives equality of the original quotient maps.

Source: derived here. -/
lemma coefficientReadout_additive_quotient_homotopy {P P' : C} (g : P' ⟶ P)
    {K L : CochainComplex C ℤ} {q q' : K ⟶ L} (h : Homotopy q q') (n : ℤ) :
    coefficientReadout_additive_source_complex_quotient Φ Ψ τ g q n =
      coefficientReadout_additive_source_complex_quotient Φ Ψ τ g q' n := by
  apply AddMonoidHom.ext
  intro z
  apply QuotientAddGroup.kerLift_injective (coefficientHomologyReadout Φ Ψ τ P' L n)
  refine Quotient.inductionOn z ?_
  intro x
  simp only [coefficientReadout_additive_quotient_readout_mk]
  exact congrArg (fun f => (Φ.map g ≫ coefficientHomologyReadout Φ Ψ τ P K n x) ≫ f)
    ((Ψ.mapHomotopy h).homologyMap_eq n)

end CochainComplex.HomComplex
