/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialMorphism
public import MathlibExt.Algebra.Homology.HomComplex.ExactFaithfulProjectiveClassReflection
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Native model maps transport coefficient-arrow polynomial kernels without source lifts

The target coefficient endomorphism is natural along the original model map.
Exactness of the target coefficient maps a native original quasi-isomorphism to
the actual mapped model isomorphism. Original readout naturality and native power
transport therefore retain finite-polynomial kernels. The argument needs no lift
of the coefficient endomorphism to an original source endomorphism, no fullness,
and no projectivity or injectivity of mapped models.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  (τ : Φ ⟶ Ψ) (P : C) [Projective P]

local instance : Ψ.PreservesHomology := exactCoefficientPreservesHomology Ψ

/-- **An actual native model map intertwines the target coefficient polynomial readout.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native coefficient $\tau:\Phi\to\Psi$, original projective $P$, integer complexes
$K,L$, original $q:K\to L$, $n\in\mathbb Z$ and native
$a\in\operatorname{End}(\operatorname{Arrow.mk}\tau)$.
For finite $A\subset\mathbb N$, integer weights $c$ and original class $x$,
$r_{\tau,K}(x);p(T_K);H^n(\Psi q)=r_{\tau,L}(q_*x);p(T_L)$,
where $T_K=H^n(a_R(K))$, $T_L=H^n(a_R(L))$ and $p(T)=\sum_{i\in A}c_iT^i$.
The actual coefficient naturality and native power maps earn this equation;
an original source-component lift is not assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_polynomial_model_naturality
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (a : End (Arrow.mk τ)) (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) ≫
        HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n =
      coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app L) n)) ^ i).asHom) := by
  have hn := NatTrans.mapHomologicalComplex_naturality a.asHom.right q
  have hh := congrArg (fun f : (Ψ.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (Ψ.mapHomologicalComplex (.up ℤ)).obj L => HomologicalComplex.homologyMap f n) hn
  simp only [HomologicalComplex.homologyMap_comp] at hh
  have hp : (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
      ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) ≫
      HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n =
      HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app L) n)) ^ i).asHom) := by
    rw [sum_comp, comp_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [zsmul_comp, comp_zsmul]
    exact congrArg (fun f => c i • f)
      (actual_end_power_intertwining _ _ _ hh.symm i)
  rw [hp, ← Category.assoc, coefficientHomologyReadout_complex_naturality]

/-- **The actual mapped native model isomorphism retains the polynomial kernel.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native coefficient $\tau$, original projective $P$, integer complexes $K,L$,
native $q:K\to L$ quasi-isomorphic at $n\in\mathbb Z$, native arrow endomorphism
$a$, finite integer polynomial $p$ and original class $x$,
$r_{\tau,K}(x);p(T_K)=0\iff r_{\tau,L}(q_*x);p(T_L)=0$.
Exact target homology preservation earns the actual mapped model isomorphism,
which cancels on the right; no faithful/full/source-lift hypothesis is used.

Source: derived here. -/
lemma coefficientHomologyReadout_polynomial_model_zero_iff
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ) [_root_.QuasiIsoAt q n]
    (a : End (Arrow.mk τ)) (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) = 0 ↔
      coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app L) n)) ^ i).asHom) = 0 := by
  have hn := coefficientHomologyReadout_polynomial_model_naturality Φ Ψ τ P q n a A c x
  constructor
  · intro h
    rw [← hn, ← Category.assoc, h, zero_comp]
  · intro h
    apply (cancel_mono (HomologicalComplex.homologyMap
      ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n)).1
    simpa only [Category.assoc, zero_comp, h] using hn

/-- **The actual native injective comparison retains polynomial kernels without source-end lifts.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P$, native injective resolutions $I,J$ of
the same $X$ and actual heterogeneous $v:I\to J$ over $\mathrm{id}_X$.
For $n\in\mathbb Z$, native arrow endomorphism $a$, finite integer polynomial $p$
and original class $x$ in the $I$-model, its target polynomial readout kernel is
equivalent before and after $v.\mathrm{hom}'_*$. Native augmentations earn the
original quasi-isomorphism; no lift of $a_L(P)$ or mapped-injectivity premise is assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_polynomial_nativeInjective_zero_iff
    {X : C} (I J : InjectiveResolution X) (v : InjectiveResolution.Hom I J (𝟙 X))
    (n : ℤ) (a : End (Arrow.mk τ)) (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) I.cochainComplex n) :
    coefficientHomologyReadout Φ Ψ τ P I.cochainComplex n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app I.cochainComplex) n)) ^ i).asHom) = 0 ↔
      coefficientHomologyReadout Φ Ψ τ P J.cochainComplex n
        (CohomologyClass.postcompAddHom v.hom' x) ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app J.cochainComplex) n)) ^ i).asHom)
        = 0 := by
  have hv : I.ι' ≫ v.hom' = J.ι' := by
    simpa only [Functor.map_id, Category.id_comp] using v.ι'_comp_hom'
  letI : _root_.QuasiIso (I.ι' ≫ v.hom') := by rw [hv]; infer_instance
  letI : _root_.QuasiIso v.hom' := _root_.quasiIso_of_comp_left I.ι' v.hom'
  exact coefficientHomologyReadout_polynomial_model_zero_iff Φ Ψ τ P v.hom' n a A c x

end CochainComplex.HomComplex
