/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutModelKernelQuotients
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutModelMaps

/-!
# Actual homotopy independence of coefficient range and quotient maps

The original native model readout of homotopic complex maps is equal.
Its actual range characteristic and the injective native range-kernel lift
therefore make the specified range and quotient maps equal. For actual
augmentation-preserving injective-model maps, the original augmentations also
earn quotient injectivity; no comparison isomorphism of models is presumed.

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
  {P P' : C} [Projective P] [Projective P'] (g : P' ⟶ P)

/-- **Actual homotopic original complex maps give the same coefficient range map.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
$\tau:\Phi\to\Psi$, original projective $P',P$, $g:P'\to P$,
integer complexes $K,L$, actual $q,q':K\to L$, native
$h:\operatorname{Homotopy}(q,q')$ and $n\in\mathbb Z$.
The specified range maps for $g,q$ and $g,q'$ are equal. Each original range
witness reduces the equation to the native model readout homotopy law;
neither mapped-source projectivity nor a desired range equality is assumed.

Source: derived here. -/
lemma coefficientReadout_source_complex_range_homotopy
    {K L : CochainComplex C ℤ} {q q' : K ⟶ L} (h : Homotopy q q') (n : ℤ) :
    coefficientReadout_source_complex_range Φ Ψ τ g q n =
      coefficientReadout_source_complex_range Φ Ψ τ g q' n := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = (coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x := by
    apply Subtype.ext
    exact hx.symm
  rw [hz]
  simp only [coefficientReadout_source_complex_range_original]
  apply Subtype.ext
  exact coefficientHomologyReadout_model_homotopy Φ Ψ τ P' h n
    (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)

/-- **Actual homotopic original complex maps give the same native coefficient quotient map.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$, $g:P'\to P$, integer complexes
$K,L$, actual $q,q':K\to L$, native $h:\operatorname{Homotopy}(q,q')$
and $n\in\mathbb Z$, the kernel-quotient maps for $g,q$ and $g,q'$ agree.
The native target range-kernel lift is injective; its original class characteristic
and the actual range homotopy law prove equality on every quotient class.

Source: derived here. -/
lemma coefficientReadout_source_complex_quotient_homotopy
    {K L : CochainComplex C ℤ} {q q' : K ⟶ L} (h : Homotopy q q') (n : ℤ) :
    coefficientReadout_source_complex_quotient Φ Ψ τ g q n =
      coefficientReadout_source_complex_quotient Φ Ψ τ g q' n := by
  apply AddMonoidHom.ext
  intro z
  apply QuotientAddGroup.rangeKerLift_injective (coefficientHomologyReadout Φ Ψ τ P' L n)
  refine Quotient.inductionOn z ?_
  intro x
  simp only [coefficientReadout_source_complex_quotient_range_mk]
  exact DFunLike.congr_fun
    (coefficientReadout_source_complex_range_homotopy Φ Ψ τ g h n)
    ((coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x)

/-- **Actual homotopic augmentation-preserving model maps retain one injective quotient operation.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$, $g:P'\to P$ with $\Phi(g)$ epic,
an original $X\in C$, native injective resolutions $I,J$ of $X$, and actual
$q,q':I^\bullet\to J^\bullet$ with
$\iota_I;q=\iota_J=\iota_I;q'$ and native $h:\operatorname{Homotopy}(q,q')$.
For every $n\in\mathbb Z$, both specified quotient maps are injective and equal.
Original augmentations earn injectivity; the actual native homotopy earns choice
independence, without mapped-injectivity or an output-isomorphism premise.

Source: derived here. -/
lemma coefficientReadout_injective_model_quotient_homotopy [Epi (Φ.map g)] {X : C}
    (I J : InjectiveResolution X) {q q' : I.cochainComplex ⟶ J.cochainComplex}
    (hq : I.ι' ≫ q = J.ι') (hq' : I.ι' ≫ q' = J.ι')
    (h : Homotopy q q') (n : ℤ) :
    Function.Injective (coefficientReadout_source_complex_quotient Φ Ψ τ g q n) ∧
      Function.Injective (coefficientReadout_source_complex_quotient Φ Ψ τ g q' n) ∧
      coefficientReadout_source_complex_quotient Φ Ψ τ g q n =
        coefficientReadout_source_complex_quotient Φ Ψ τ g q' n :=
  ⟨coefficientReadout_injective_model_source_quotient_injective Φ Ψ τ g I J q hq n,
    coefficientReadout_injective_model_source_quotient_injective Φ Ψ τ g I J q' hq' n,
    coefficientReadout_source_complex_quotient_homotopy Φ Ψ τ g h n⟩

end CochainComplex.HomComplex
