/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Coefficient readouts of actual resolution-model maps

An original quasi-isomorphism transports projective-source classes faithfully
through the coefficient readout. This is a statement on original classes and their
actual mapped representatives, not an assertion that the mapped source is projective
or that a mapped injective resolution remains injective. Actual homotopies give
readout independence. Native injective-resolution augmentations earn the required
quasi-isomorphism for a model map preserving the original object.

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

/-- **A native original quasi-isomorphism retains zero reflection through coefficients.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi:C\to D$,
$\tau:\Phi\to\Psi$, projective $P$, integer complexes $K,L$, $q:K\to L$,
$n\in\mathbb Z$ and original class $x$. Assume $\Psi$ is exact and faithful,
$\tau_P$ is epic, and the original $q$ is a native quasi-isomorphism at $n$.
Then $r_{\tau,P,L,n}(q_*x)=0\iff x=0$. The native homology map of $q$ is
invertible by its quasi-isomorphism; no mapped-model isomorphism is supplied.

Source: derived here. -/
lemma coefficientHomologyReadout_model_reflects_zero [Ψ.Faithful] [Epi (τ.app P)]
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    [HomologicalComplex.QuasiIsoAt q n]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) = 0 ↔
      x = 0 := by
  letI : IsIso (HomologicalComplex.homologyMap q n) :=
    (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap q n).1 inferInstance
  constructor
  · intro h
    have hq := (coefficientHomologyReadout_reflects_zero Φ Ψ τ P L n
      (CohomologyClass.postcompAddHom q x)).1 h
    have hr := congrArg (projectiveHomologyReader P L n) hq
    rw [projectiveHomologyReader_complex_naturality, map_zero] at hr
    have hx : projectiveHomologyReader P K n x = 0 :=
      (cancel_mono (HomologicalComplex.homologyMap q n)).1
        (by simpa only [zero_comp] using hr)
    apply (projectiveHomologyReader P K n).injective
    simpa only [map_zero] using hx
  · intro h
    simp only [h, map_zero]

/-- **The actual composite model readout is injective on original classes.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau:\Phi\to\Psi$ with epic $\tau_P$, projective $P$,
integer complexes $K,L$, native $q:K\to L$ quasi-isomorphic at $n\in\mathbb Z$,
the additive composite $r_{\tau,P,L,n}\circ q_*$ is injective. Only classes
coming from the original source quotient are involved.

Source: derived here. -/
lemma coefficientHomologyReadout_model_injective [Ψ.Faithful] [Epi (τ.app P)]
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    [HomologicalComplex.QuasiIsoAt q n] :
    Function.Injective ((coefficientHomologyReadout Φ Ψ τ P L n).comp
      (CohomologyClass.postcompAddHom q)) := by
  intro x y h
  have hz : coefficientHomologyReadout Φ Ψ τ P L n
      (CohomologyClass.postcompAddHom q (x - y)) = 0 := by
    change coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) =
      coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q y) at h
    rw [map_sub, map_sub, h, sub_self]
  exact sub_eq_zero.mp
    ((coefficientHomologyReadout_model_reflects_zero Φ Ψ τ P q n (x - y)).1 hz)

/-- **The coefficient-model kernel criterion recovers the original incoming primitive.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau:\Phi\to\Psi$ with epic $\tau_P$, projective $P$,
integer complexes $K,L$, native $q:K\to L$ quasi-isomorphic at $n\in\mathbb Z$,
and $f:P\to K^n$ with $f;d_K=0$. The actual readout of $q_*[f]$ is zero if
and only if an original $b:P\to K^{n-1}$ satisfies $b;d_K^{n-1,n}=f$.
The primitive belongs to $K$, without any projectivity premise on $\Phi P$.

Source: derived here. -/
lemma coefficientHomologyReadout_model_boundary_iff [Ψ.Faithful] [Epi (τ.app P)]
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    [HomologicalComplex.QuasiIsoAt q n] (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    coefficientHomologyReadout Φ Ψ τ P L n
        (CohomologyClass.postcompAddHom q
          (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf))) = 0 ↔
      ∃ b : P ⟶ K.X (n - 1), b ≫ K.d (n - 1) n = f := by
  rw [coefficientHomologyReadout_model_reflects_zero Φ Ψ τ P q n,
    CohomologyClass.mk_eq_zero_iff,
    Cocycle.fromSingleMk_mem_coboundaries_iff f
      (zero_add n) (n + 1) rfl hf (n - 1) (by omega)]

/-- **Actual homotopies make the model readout independent of the chain-map choice.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
natural $\tau:\Phi\to\Psi$, projective $P$, integer complexes $K,L$,
$q,q':K\to L$, an actual homotopy $h:q\simeq q'$, $n\in\mathbb Z$ and class
$x$, one has $r_{\tau,P,L,n}(q_*x)=r_{\tau,P,L,n}(q'_*x)$.
The native mapped homotopy gives equality of the original homology maps;
faithfulness, epic components and quasi-isomorphisms are not required here.

Source: derived here. -/
lemma coefficientHomologyReadout_model_homotopy {K L : CochainComplex C ℤ}
    {q q' : K ⟶ L} (h : Homotopy q q') (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) =
      coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q' x) := by
  rw [← coefficientHomologyReadout_complex_naturality Φ Ψ τ P q n x,
    ← coefficientHomologyReadout_complex_naturality Φ Ψ τ P q' n x,
    (Ψ.mapHomotopy h).homologyMap_eq n]

/-- **An actual injective-model augmentation earns coefficient zero reflection.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau:\Phi\to\Psi$ with epic $\tau_P$, projective $P$,
$X\in C$, native injective resolutions $I,J$ of $X$, and
$q:I_{\mathbb Z}\to J_{\mathbb Z}$ with actual augmentations $\iota_I;q=\iota_J$.
For $n\in\mathbb Z$ and $x\in H^n\operatorname{Hom}(P[0],I_{\mathbb Z})$,
$r_{\tau,P,J_{\mathbb Z},n}(q_*x)=0\iff x=0$. Two-out-of-three for the native
augmentations earns the original quasi-isomorphism; no mapped injective model
or Ext comparison is assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_injectiveModel_reflects_zero
    [Ψ.Faithful] [Epi (τ.app P)] {X : C}
    (I J : InjectiveResolution X) (q : I.cochainComplex ⟶ J.cochainComplex)
    (hq : I.ι' ≫ q = J.ι') (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) I.cochainComplex n) :
    coefficientHomologyReadout Φ Ψ τ P J.cochainComplex n
        (CohomologyClass.postcompAddHom q x) = 0 ↔ x = 0 := by
  letI : HomologicalComplex.QuasiIso (I.ι' ≫ q) := by rw [hq]; infer_instance
  letI : HomologicalComplex.QuasiIso q :=
    HomologicalComplex.quasiIso_of_comp_left I.ι' q
  exact coefficientHomologyReadout_model_reflects_zero Φ Ψ τ P q n x

/-- **The native heterogeneous resolution map supplies its own augmentation equation.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact faithful
$\Psi$, natural $\tau:\Phi\to\Psi$ with epic $\tau_P$, projective $P$,
$X\in C$, native injective resolutions $I,J$ of $X$, and
$v:\operatorname{InjectiveResolution.Hom}(I,J,\mathrm{id}_X)$, the native
$v.\mathrm{hom}'$ satisfies $\iota_I;v.\mathrm{hom}'=\iota_J$.
Its actual coefficient readout reflects zero of every original class in every
integer degree, without a separate model-comparison premise.

Source: derived here. -/
lemma coefficientHomologyReadout_nativeInjectiveHom_reflects_zero
    [Ψ.Faithful] [Epi (τ.app P)] {X : C}
    (I J : InjectiveResolution X) (v : InjectiveResolution.Hom I J (𝟙 X)) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) I.cochainComplex n) :
    coefficientHomologyReadout Φ Ψ τ P J.cochainComplex n
        (CohomologyClass.postcompAddHom v.hom' x) = 0 ↔ x = 0 := by
  apply coefficientHomologyReadout_injectiveModel_reflects_zero Φ Ψ τ P I J v.hom'
  simpa only [Functor.map_id, Category.id_comp] using v.ι'_comp_hom'

end CochainComplex.HomComplex
