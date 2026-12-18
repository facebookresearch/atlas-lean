/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndEigenReflection
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutModelMaps
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Integer source scalars and actual model transport of coefficient eigenspaces

Native single-source cocycles identify quotient precomposition by an original
integer multiple of the identity with the same integer action on the class.
Coefficient eigenspaces are also invariant under actual original quasi-isomorphisms.
Their model reflection uses the earned injective composite readout, so no
projectivity of mapped sources or injectivity of mapped resolutions is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **Original single-source precomposition retains the native integer scalar.**
Fix abelian $C:\mathrm{Type}\,u_C$ with Hom world $v_C$, arbitrary $P$, integer
complex $K$, $n,k\in\mathbb Z$ and original class
$x\in H^n\operatorname{Hom}(P[0],K)$. Then
$(k\,\mathrm{id}_P)^*x=kx$, using the native single-functor source map.
Native cocycle surjectivity, source precomposition and scalar multiplication
prove the equation without an additional linear-category assumption.

Source: derived here. -/
lemma singleSourceClass_precomp_integer_identity (P : C) (K : CochainComplex C ℤ)
    (n k : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    CohomologyClass.precompAddHom
        ((CochainComplex.singleFunctor C 0).map (k • 𝟙 P)) x = k • x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  simp only [CohomologyClass.precompAddHom_mk, ← Cocycle.fromSingleMk_precomp,
    zsmul_comp, Category.id_comp, Cocycle.fromSingleMk_smul, CohomologyClass.mk_smul]

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] [Ψ.Faithful]
  (τ : Φ ⟶ Ψ) (P : C) [Projective P] [Epi (τ.app P)]

/-- **An actual original quasi-isomorphism retains the coefficient eigenvalue criterion.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$ with epic $\tau_P$, projective $P$, integer complexes
$K,L$, native $q:K\to L$ quasi-isomorphic at $n\in\mathbb Z$, native arrow
endomorphism $a$, original $e:P\to P$ with $(a_L)_P=\Phi(e)$, $r\in\mathbb Z$
and original class $x$. The coefficient readout of $q_*x$ has eigenvalue $r$
under $H^n((a_R)_L)$ if and only if the readout of $x$ has eigenvalue $r$
under $H^n((a_R)_K)$. The original model composite is injective by native
quasi-isomorphism, without an isomorphism premise for mapped source cohomology.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_model_eigenvalue_iff
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    [_root_.QuasiIsoAt q n]
    (a : End (Arrow.mk τ)) (e : P ⟶ P) (he : a.asHom.left.app P = Φ.map e) (r : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app L) n =
        r • coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) ↔
      coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n =
        r • coefficientHomologyReadout Φ Ψ τ P K n x := by
  rw [coefficientHomologyReadout_arrowEnd_eigenvalue_iff Φ Ψ τ P L n a e he r,
    coefficientHomologyReadout_arrowEnd_eigenvalue_iff Φ Ψ τ P K n a e he r]
  constructor
  · intro h
    have hq : CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map e) x) =
        CohomologyClass.postcompAddHom q (r • x) := by
      rw [CohomologyClass.precomp_postcomp_rectangle, map_zsmul, h]
    apply coefficientHomologyReadout_model_injective Φ Ψ τ P q n
    change coefficientHomologyReadout Φ Ψ τ P L n
        (CohomologyClass.postcompAddHom q
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map e) x)) =
      coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q (r • x))
    rw [hq]
  · intro h
    rw [← CohomologyClass.precomp_postcomp_rectangle, h, map_zsmul]

/-- **Native injective-resolution comparisons retain the actual coefficient eigenspace.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$ with epic $\tau_P$, projective $P$, native injective
resolutions $I,J$ of the same $X$, actual native
$v:\operatorname{InjectiveResolution.Hom}(I,J,\mathrm{id}_X)$, $n,r\in\mathbb Z$,
native arrow endomorphism $a$, original $e$ with its component equality, and
$x\in H^n\operatorname{Hom}(P[0],I_{\mathbb Z})$, the readout eigenvalue condition
is equivalent before and after $v.\mathrm{hom}'_*$. Native augmentations earn
the original model quasi-isomorphism; no mapped injectivity is asserted.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowEnd_nativeInjective_eigenvalue_iff
    {X : C} (I J : InjectiveResolution X) (v : InjectiveResolution.Hom I J (𝟙 X))
    (n : ℤ) (a : End (Arrow.mk τ)) (e : P ⟶ P)
    (he : a.asHom.left.app P = Φ.map e) (r : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) I.cochainComplex n) :
    coefficientHomologyReadout Φ Ψ τ P J.cochainComplex n
        (CohomologyClass.postcompAddHom v.hom' x) ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app J.cochainComplex) n =
        r • coefficientHomologyReadout Φ Ψ τ P J.cochainComplex n
          (CohomologyClass.postcompAddHom v.hom' x) ↔
      coefficientHomologyReadout Φ Ψ τ P I.cochainComplex n x ≫
        HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app I.cochainComplex) n =
        r • coefficientHomologyReadout Φ Ψ τ P I.cochainComplex n x := by
  have hv : I.ι' ≫ v.hom' = J.ι' := by
    simpa only [Functor.map_id, Category.id_comp] using v.ι'_comp_hom'
  letI : _root_.QuasiIso (I.ι' ≫ v.hom') := by rw [hv]; infer_instance
  letI : _root_.QuasiIso v.hom' :=
    _root_.quasiIso_of_comp_left I.ι' v.hom'
  exact coefficientHomologyReadout_arrowEnd_model_eigenvalue_iff
    Φ Ψ τ P v.hom' n a e he r x

end CochainComplex.HomComplex
