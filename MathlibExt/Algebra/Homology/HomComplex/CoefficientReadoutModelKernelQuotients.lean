/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutSourceComplexQuotients
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Actual model maps reflect coefficient kernels and quotient classes

A native original quasi-isomorphism gives the required homology isomorphism after
an exact target coefficient. Together with an epic mapped original source map,
it reflects the actual readout kernel and makes the specified range and native
kernel-quotient maps injective. Native injective-resolution augmentations earn
this condition for an actual map between models of the same original object.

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
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] (τ : Φ ⟶ Ψ)
  {P P' : C} [Projective P] [Projective P'] (g : P' ⟶ P) [Epi (Φ.map g)]

/-- **An actual original model map reflects the coefficient readout kernel.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
$\tau:\Phi\to\Psi$, original projective $P',P$, $g:P'\to P$ with
$\Phi(g)$ epic, integer complexes $K,L$, native $q:K\to L$ quasi-isomorphic
at $n\in\mathbb Z$, and original class $x$.
Then $r_{P',L}(q_*g^*x)=0\iff r_{P,K}(x)=0$. Native preservation of
homology earns the target homology isomorphism; neither coefficient faithfulness
nor vanishing of the original class is assumed.

Source: derived here. -/
lemma coefficientReadout_model_source_kernel_iff {K L : CochainComplex C ℤ}
    (q : K ⟶ L) (n : ℤ) [_root_.QuasiIsoAt q n]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P' L n
        (CohomologyClass.postcompAddHom q
          (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) = 0 ↔
      coefficientHomologyReadout Φ Ψ τ P K n x = 0 := by
  letI : _root_.QuasiIsoAt ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n := by infer_instance
  letI : IsIso (HomologicalComplex.homologyMap
      ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n) :=
    (_root_.quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  rw [coefficientReadout_source_complex_rectangle]
  constructor
  · intro h
    apply (cancel_epi (Φ.map g)).1
    apply (cancel_mono (HomologicalComplex.homologyMap
      ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n)).1
    simpa only [comp_zero, zero_comp] using h
  · intro h
    rw [h, comp_zero, zero_comp]

/-- **The actual original model map is injective on native readout ranges.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$, $g:P'\to P$ with $\Phi(g)$ epic,
integer $q:K\to L$ quasi-isomorphic at $n\in\mathbb Z$, the actual
source-complex range map is injective. Cancellation uses the earned native
$H^n(\Psi q)$ isomorphism and the given actual source epimorphism.
No surjectivity onto the larger target Hom group is inferred.

Source: derived here. -/
lemma coefficientReadout_model_source_range_injective {K L : CochainComplex C ℤ}
    (q : K ⟶ L) (n : ℤ) [_root_.QuasiIsoAt q n] :
    Function.Injective (coefficientReadout_source_complex_range Φ Ψ τ g q n) := by
  letI : _root_.QuasiIsoAt ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n := by infer_instance
  letI : IsIso (HomologicalComplex.homologyMap
      ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n) :=
    (_root_.quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  intro z z' h
  apply Subtype.ext
  have hh := congrArg (fun w => w.val) h
  change (Φ.map g ≫ z.val) ≫ HomologicalComplex.homologyMap
      ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n =
    (Φ.map g ≫ z'.val) ≫ HomologicalComplex.homologyMap
      ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n at hh
  exact (cancel_epi (Φ.map g)).1 ((cancel_mono (HomologicalComplex.homologyMap
    ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n)).1 hh)

/-- **The actual original model map is injective on native coefficient kernel quotients.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$, epic $\Phi(g)$ for $g:P'\to P$,
integer complexes $K,L$ and native $q:K\to L$ quasi-isomorphic at
$n\in\mathbb Z$. The specified source-complex map between the native readout
kernel quotients is injective. Its native range factor and the preceding actual
range injectivity prove the result on every original quotient class.

Source: derived here. -/
lemma coefficientReadout_model_source_quotient_injective {K L : CochainComplex C ℤ}
    (q : K ⟶ L) (n : ℤ) [_root_.QuasiIsoAt q n] :
    Function.Injective (coefficientReadout_source_complex_quotient Φ Ψ τ g q n) := by
  intro z z' h
  apply QuotientAddGroup.rangeKerLift_injective (coefficientHomologyReadout Φ Ψ τ P K n)
  apply coefficientReadout_model_source_range_injective Φ Ψ τ g q n
  refine Quotient.inductionOn₂ z z' (fun x y h => ?_) h
  have hh := congrArg
    (QuotientAddGroup.rangeKerLift (coefficientHomologyReadout Φ Ψ τ P' L n)) h
  simpa only [coefficientReadout_source_complex_quotient_range_mk] using hh

/-- **An actual augmentation-preserving injective-model map retains native quotient injectivity.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$ and epic $\Phi(g)$, fix an original
$X\in C$, native $I,J:\operatorname{InjectiveResolution}(X)$ and actual
$q:I^\bullet\to J^\bullet$ with $\iota_I;q=\iota_J$.
For every $n\in\mathbb Z$, the native coefficient kernel-quotient map for
$g,q$ is injective. The two original native augmentations earn $q$'s
quasi-isomorphism; no mapped-injectivity or model-isomorphism premise is used.

Source: derived here. -/
lemma coefficientReadout_injective_model_source_quotient_injective {X : C}
    (I J : InjectiveResolution X) (q : I.cochainComplex ⟶ J.cochainComplex)
    (hq : I.ι' ≫ q = J.ι') (n : ℤ) :
    Function.Injective (coefficientReadout_source_complex_quotient Φ Ψ τ g q n) := by
  letI : _root_.QuasiIso (I.ι' ≫ q) := by
    rw [hq]
    infer_instance
  letI : _root_.QuasiIso q := _root_.quasiIso_of_comp_left I.ι' q
  exact coefficientReadout_model_source_quotient_injective Φ Ψ τ g q n

end CochainComplex.HomComplex
