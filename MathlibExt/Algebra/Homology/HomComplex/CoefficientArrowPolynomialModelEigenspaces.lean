/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndOriginalPolynomial
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutModelMaps

/-!
# Finite-polynomial coefficient eigenspaces across actual native models

An actual native original quasi-isomorphism identifies the original quotient
eigenvalue equation of a finite integer polynomial source endomorphism. The earned
coefficient polynomial characteristic therefore retains the actual target homology
eigenspace before and after the model map. Native injective-resolution augmentations
supply the comparison without a new group isomorphism or a mapped-model hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] [Ψ.Faithful]
  (τ : Φ ⟶ Ψ) (P : C) [Projective P] [Epi (τ.app P)]

/-- **An actual native model map preserves the finite-polynomial coefficient eigenspace.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$ with epic $\tau_P$, projective $P$, integer complexes
$K,L$, native $q:K\to L$ quasi-isomorphic at $n\in\mathbb Z$, native arrow
endomorphism $a$, and original $e:P\to P$ with $(a_L)_P=\Phi(e)$.
For finite $A\subset\mathbb N$, integer weights $c$, eigenvalue $r\in\mathbb Z$
and original class $x$, the actual coefficient readout of $q_*x$ has eigenvalue
$r$ under $\sum_{i\in A}c_iH^n((a_R)_L)^i$ if and only if the readout of $x$
has eigenvalue $r$ under $\sum_{i\in A}c_iH^n((a_R)_K)^i$.
The original polynomial quotient equation and injectivity of the model readout composite
earn the equivalence, without a mapped-source projectivity premise.

Source: derived here. -/
lemma coefficientHomologyReadout_polynomial_model_eigenvalue_iff
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    [_root_.QuasiIsoAt q n]
    (a : End (Arrow.mk τ)) (e : P ⟶ P) (he : a.asHom.left.app P = Φ.map e)
    (A : Finset ℕ) (c : ℕ → ℤ) (r : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app L) n)) ^ i).asHom) =
        r • coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) ↔
      coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
        r • coefficientHomologyReadout Φ Ψ τ P K n x := by
  rw [coefficientHomologyReadout_arrowEnd_polynomial_eigenvalue_iff
      Φ Ψ τ P L n a e he A c r,
    coefficientHomologyReadout_arrowEnd_polynomial_eigenvalue_iff
      Φ Ψ τ P K n a e he A c r]
  constructor
  · intro h
    have hq : CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map
          (∑ i ∈ A, c i • ((End.of e) ^ i).asHom)) x) =
        CohomologyClass.postcompAddHom q (r • x) := by
      rw [CohomologyClass.precomp_postcomp_rectangle, map_zsmul, h]
    apply coefficientHomologyReadout_model_injective Φ Ψ τ P q n
    change coefficientHomologyReadout Φ Ψ τ P L n
        (CohomologyClass.postcompAddHom q
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map
            (∑ i ∈ A, c i • ((End.of e) ^ i).asHom)) x)) =
      coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q (r • x))
    rw [hq]
  · intro h
    rw [← CohomologyClass.precomp_postcomp_rectangle, h, map_zsmul]

/-- **The actual native injective comparison retains finite-polynomial coefficient eigenspaces.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau$ with epic $\tau_P$, projective $P$, native injective
resolutions $I,J$ of the same $X$, and actual native
$v:\operatorname{InjectiveResolution.Hom}(I,J,\mathrm{id}_X)$, fix $n,r\in\mathbb Z$,
native arrow endomorphism $a$, original $e$ with its component equality, finite
$A$, integer weights $c$ and original class $x$ in the $I$-model.
The actual target polynomial eigenvalue condition is equivalent before and after
$v.\mathrm{hom}'_*$. Native augmentations supply the original quasi-isomorphism;
mapped injectivity, mapped projectivity and an expected comparison are not assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_polynomial_nativeInjective_eigenvalue_iff
    {X : C} (I J : InjectiveResolution X) (v : InjectiveResolution.Hom I J (𝟙 X))
    (n : ℤ) (a : End (Arrow.mk τ)) (e : P ⟶ P) (he : a.asHom.left.app P = Φ.map e)
    (A : Finset ℕ) (c : ℕ → ℤ) (r : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) I.cochainComplex n) :
    coefficientHomologyReadout Φ Ψ τ P J.cochainComplex n
        (CohomologyClass.postcompAddHom v.hom' x) ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app J.cochainComplex) n)) ^ i).asHom) =
        r • coefficientHomologyReadout Φ Ψ τ P J.cochainComplex n
          (CohomologyClass.postcompAddHom v.hom' x) ↔
      coefficientHomologyReadout Φ Ψ τ P I.cochainComplex n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app I.cochainComplex) n)) ^ i).asHom) =
        r • coefficientHomologyReadout Φ Ψ τ P I.cochainComplex n x := by
  have hv : I.ι' ≫ v.hom' = J.ι' := by
    simpa only [Functor.map_id, Category.id_comp] using v.ι'_comp_hom'
  letI : _root_.QuasiIso (I.ι' ≫ v.hom') := by rw [hv]; infer_instance
  letI : _root_.QuasiIso v.hom' :=
    _root_.quasiIso_of_comp_left I.ι' v.hom'
  exact coefficientHomologyReadout_polynomial_model_eigenvalue_iff
    Φ Ψ τ P v.hom' n a e he A c r x

end CochainComplex.HomComplex
