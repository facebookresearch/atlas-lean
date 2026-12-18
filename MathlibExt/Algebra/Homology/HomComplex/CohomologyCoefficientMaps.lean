/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedCocycleBoundary

/-!
# Original source and target maps on the native cohomology quotient

Precomposition and postcomposition preserve incoming coboundaries by their actual
native cochain formulas. Quotient descent gives source and target additive maps.
Their existing homotopy-category readers use the original complex morphisms, and
the two quotient operations commute in a source-target coefficient rectangle.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K K' K'' L L' L'' : CochainComplex C ℤ} {n : ℤ}

namespace Cocycle

/-- **Original source precomposition is additive on native cocycles.**
Fix preadditive $C:\mathrm{Type}\,u$ with Hom world $v$, integer complexes
$K',K,L$, $n\in\mathbb Z$ and $a:K'\to K$. The actual source operation
$a^*:Z^n\operatorname{Hom}(K,L)\to^+Z^n\operatorname{Hom}(K',L)$ sends $z$ to
the existing native cocycle $a^*z$.

Source: derived here. -/
def precompAddHom (a : K' ⟶ K) : Cocycle K L n →+ Cocycle K' L n where
  toFun z := z.precomp a
  map_zero' := by
    apply Cocycle.equivHomShift.symm.injective
    simp only [Cocycle.equivHomShift_symm_precomp, AddEquiv.map_zero, comp_zero]
  map_add' z w := by
    apply Cocycle.equivHomShift.symm.injective
    simp only [Cocycle.equivHomShift_symm_precomp, AddEquiv.map_add, comp_add]

/-- **Original target postcomposition is additive on native cocycles.**
For preadditive $C$ with Hom world $v$, integer complexes $K,L,L'$,
$n\in\mathbb Z$ and $b:L\to L'$, the actual target operation
$b_*:Z^n\operatorname{Hom}(K,L)\to^+Z^n\operatorname{Hom}(K,L')$ sends $z$ to
the existing native cocycle $z;b$.

Source: derived here. -/
def postcompAddHom (b : L ⟶ L') : Cocycle K L n →+ Cocycle K L' n where
  toFun z := z.postcomp b
  map_zero' := by
    apply Cocycle.equivHomShift.symm.injective
    simp only [Cocycle.equivHomShift_symm_postcomp, AddEquiv.map_zero, zero_comp]
  map_add' z w := by
    apply Cocycle.equivHomShift.symm.injective
    simp only [Cocycle.equivHomShift_symm_postcomp, AddEquiv.map_add, add_comp]

/-- **Source precomposition maps an actual incoming boundary to an incoming boundary.**
Fix preadditive $C$, integer complexes $K',K,L$, $n\in\mathbb Z$, $a:K'\to K$
and native cocycle $z$. If $z=\delta\beta$, the original native formula
$\delta(a^*\beta)=a^*(\delta\beta)$ proves
$a^*z\in B^n\operatorname{Hom}(K',L)$.

Source: derived here. -/
lemma precomp_mem_coboundaries (a : K' ⟶ K) (z : Cocycle K L n)
    (hz : z ∈ coboundaries K L n) : z.precomp a ∈ coboundaries K' L n := by
  rw [mem_coboundaries_iff z (n - 1) (by simp)] at hz
  obtain ⟨β, hβ⟩ := hz
  rw [mem_coboundaries_iff _ (n - 1) (by simp)]
  refine ⟨(Cochain.ofHom a).comp β (zero_add _), ?_⟩
  change δ (n - 1) n ((Cochain.ofHom a).comp β (zero_add _)) =
    (Cochain.ofHom a).comp (z : Cochain K L n) (zero_add _)
  rw [δ_ofHom_comp, hβ]

/-- **Target postcomposition maps an actual incoming boundary to an incoming boundary.**
For preadditive $C$, integer complexes $K,L,L'$, $n\in\mathbb Z$, $b:L\to L'$
and native cocycle $z=\delta\beta$, the original native identity
$\delta(\beta;b)=(\delta\beta);b$ proves $z;b\in B^n\operatorname{Hom}(K,L')$.

Source: derived here. -/
lemma postcomp_mem_coboundaries (b : L ⟶ L') (z : Cocycle K L n)
    (hz : z ∈ coboundaries K L n) : z.postcomp b ∈ coboundaries K L' n := by
  rw [mem_coboundaries_iff z (n - 1) (by simp)] at hz
  obtain ⟨β, hβ⟩ := hz
  rw [mem_coboundaries_iff _ (n - 1) (by simp)]
  refine ⟨β.comp (Cochain.ofHom b) (add_zero _), ?_⟩
  change δ (n - 1) n (β.comp (Cochain.ofHom b) (add_zero _)) =
    (z : Cochain K L n).comp (Cochain.ofHom b) (add_zero _)
  rw [δ_comp_ofHom, hβ]

end Cocycle

namespace CohomologyClass

/-- **Original source precomposition descends to the native cohomology quotient.**
Fix preadditive $C$ with Hom world $v$, integer complexes $K',K,L$,
$n\in\mathbb Z$ and $a:K'\to K$. Earned boundary preservation gives
$a^*:H^n\operatorname{Hom}(K,L)\to^+H^n\operatorname{Hom}(K',L)$ with
$a^*[z]=[a^*z]$ in the original quotient.

Source: derived here. -/
def precompAddHom (a : K' ⟶ K) : CohomologyClass K L n →+ CohomologyClass K' L n :=
  descAddMonoidHom ((mkAddMonoidHom _ _ _).comp (Cocycle.precompAddHom a)) (by
    intro z hz
    change CohomologyClass.mk (z.precomp a) = 0
    exact (mk_eq_zero_iff _).2 (Cocycle.precomp_mem_coboundaries a z hz))

/-- **Original target postcomposition descends to the native cohomology quotient.**
For preadditive $C$ with Hom world $v$, integer complexes $K,L,L'$,
$n\in\mathbb Z$ and $b:L\to L'$, earned boundary preservation gives
$b_*:H^n\operatorname{Hom}(K,L)\to^+H^n\operatorname{Hom}(K,L')$ with
$b_*[z]=[z;b]$ in the original quotient.

Source: derived here. -/
def postcompAddHom (b : L ⟶ L') : CohomologyClass K L n →+ CohomologyClass K L' n :=
  descAddMonoidHom ((mkAddMonoidHom _ _ _).comp (Cocycle.postcompAddHom b)) (by
    intro z hz
    change CohomologyClass.mk (z.postcomp b) = 0
    exact (mk_eq_zero_iff _).2 (Cocycle.postcomp_mem_coboundaries b z hz))

/-- **Source quotient precomposition has the original cocycle characteristic.**
For preadditive $C$, integer complexes $K',K,L$, $n\in\mathbb Z$,
$a:K'\to K$ and native cocycle $z$, one has $a^*[z]=[a^*z]$.

Source: derived here. -/
lemma precompAddHom_mk (a : K' ⟶ K) (z : Cocycle K L n) :
    precompAddHom a (mk z) = mk (z.precomp a) := rfl

/-- **Target quotient postcomposition has the original cocycle characteristic.**
For preadditive $C$, integer complexes $K,L,L'$, $n\in\mathbb Z$,
$b:L\to L'$ and native cocycle $z$, one has $b_*[z]=[z;b]$.

Source: derived here. -/
lemma postcompAddHom_mk (b : L ⟶ L') (z : Cocycle K L n) :
    postcompAddHom b (mk z) = mk (z.postcomp b) := rfl

/-- **Source precomposition agrees with the original native homotopy-category reader.**
Fix preadditive $C$, integer complexes $K',K,L$, $n\in\mathbb Z$, $a:K'\to K$
and $x\in H^n\operatorname{Hom}(K,L)$. For native quotient $Q$ and native reader
$\rho$, one has $\rho(a^*x)=Q(a);\rho(x)$.

Source: derived here. -/
lemma toHom_precompAddHom (a : K' ⟶ K) (x : CohomologyClass K L n) :
    toHom (precompAddHom a x) = (HomotopyCategory.quotient C (.up ℤ)).map a ≫ toHom x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [precompAddHom_mk, toHom_mk, Cocycle.equivHomShift_symm_precomp,
    Functor.map_comp, toHom_mk]

/-- **Target postcomposition agrees with the original native homotopy-category reader.**
For preadditive $C$, integer complexes $K,L,L'$, $n\in\mathbb Z$, $b:L\to L'$
and $x\in H^n\operatorname{Hom}(K,L)$, the native quotient $Q$ and reader $\rho$
satisfy $\rho(b_*x)=\rho(x);Q(b\llbracket n\rrbracket)$.
The shifted factor is the actual original complex morphism.

Source: derived here. -/
lemma toHom_postcompAddHom (b : L ⟶ L') (x : CohomologyClass K L n) :
    toHom (postcompAddHom b x) = toHom x ≫
      (HomotopyCategory.quotient C (.up ℤ)).map (b⟦n⟧') := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [postcompAddHom_mk, toHom_mk, Cocycle.equivHomShift_symm_postcomp,
    Functor.map_comp, toHom_mk]

/-- **Original source and target coefficients commute on the cohomology quotient.**
Fix preadditive $C$, integer complexes $K',K,L,L'$, $n\in\mathbb Z$,
$a:K'\to K$, $b:L\to L'$ and $x\in H^n\operatorname{Hom}(K,L)$.
Then $b_*(a^*x)=a^*(b_*x)$ in $H^n\operatorname{Hom}(K',L')$.

Source: derived here. -/
lemma precomp_postcomp_rectangle (a : K' ⟶ K) (b : L ⟶ L')
    (x : CohomologyClass K L n) :
    postcompAddHom b (precompAddHom a x) = precompAddHom a (postcompAddHom b x) := by
  apply (CohomologyClass.homAddEquiv).injective
  change toHom _ = toHom _
  rw [toHom_postcompAddHom, toHom_precompAddHom,
    toHom_precompAddHom, toHom_postcompAddHom, Category.assoc]

end CohomologyClass

end CochainComplex.HomComplex
