/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEpicSourceKernelDescent
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutAdditiveQuotientTransport

/-!
# Actual epic-source factor naturality and ordered composition

The native epic-source factor retains the actual original source-complex class
map and compared coefficient readout. Two epic-source factors compose through
the existing native range-kernel isomorphism of the intermediate readout. Their
original quotient generator formulas prove the order, without a new isomorphism
factory, source sections, or exact coefficients.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ Φ' Ψ' : C ⥤ D) [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive]
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ') (s : Arrow.mk τ ⟶ Arrow.mk κ)

/-- **The epic-source image factor retains the additive original source-complex rectangle.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, arbitrary original $P',P$, epic actual $s_L(P')$ and
$s_L(P)$, $g:P'\to P$, integer complexes $K,L$, $q:K\to L$ and
$n\in\mathbb Z$. For every native original $r_\tau$ kernel-quotient class
$z$, the factor after the additive quotient map has value
$\Phi'(g);F_s(z);H^n(\Psi' q)$. The original quotient generator characteristic
and actual additive readout rectangle prove the result without exactness or projectivity.

Source: derived here. -/
lemma coefficientArrow_epic_factor_source_complex_value {P P' : C}
    [Epi (s.left.app P)] [Epi (s.left.app P')]
    (g : P' ⟶ P) {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (z : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker) :
    (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P' L n
      (coefficientReadout_additive_source_complex_quotient Φ Ψ τ g q n z)).val =
      (Φ'.map g ≫ (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n z).val) ≫
        HomologicalComplex.homologyMap ((Ψ'.mapHomologicalComplex (.up ℤ)).map q) n := by
  refine Quotient.inductionOn z ?_
  intro x
  rw [coefficientReadout_additive_source_complex_quotient_mk]
  change coefficientHomologyReadout Φ' Ψ' κ P' L n
      (CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) =
    (Φ'.map g ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x) ≫ _
  exact coefficientHomologyReadout_source_complex_additive Φ' Ψ' κ g q n x

section Composition

variable (Φ'' Ψ'' : C ⥤ D) [Φ''.Additive] [Ψ''.Additive]
  (μ : Φ'' ⟶ Ψ'') (t : Arrow.mk κ ⟶ Arrow.mk μ)
  (P : C) [Epi (s.left.app P)] [Epi (t.left.app P)]
  (K : CochainComplex C ℤ) (n : ℤ)

private instance composite_source_epi : Epi ((s ≫ t).left.app P) := by
  change Epi (s.left.app P ≫ t.left.app P)
  infer_instance

/-- **Two actual epic-source factors compose through the native intermediate range-kernel map.**
For abelian $C,D$ with independent worlds, six additive coefficients, native
$s:\tau\to\kappa$, $t:\kappa\to\mu$, epic actual $s_L(P)$ and $t_L(P)$,
arbitrary original $P$, integer complex $K$ and $n\in\mathbb Z$, the factor
for $t$ after the inverse native intermediate range-kernel isomorphism and factor
for $s$ equals the factor for $s;t$. The native isomorphism is exactly the
existing $H^n\operatorname{Hom}(P[0],K)/\ker r_\kappa\simeq\operatorname{range}(r_\kappa)$.
Every original generator maps to the same actual $r_\mu$ image.

Source: derived here. -/
lemma coefficientArrow_epic_factor_composition :
    (coefficientArrow_epic_source_range_factor Φ' Ψ' Φ'' Ψ'' κ μ t P K n).comp
        ((QuotientAddGroup.quotientKerEquivRange
          (coefficientHomologyReadout Φ' Ψ' κ P K n)).symm.toAddMonoidHom.comp
          (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n)) =
      coefficientArrow_epic_source_range_factor Φ Ψ Φ'' Ψ'' τ μ (s ≫ t) P K n := by
  apply AddMonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  change coefficientArrow_epic_source_range_factor Φ' Ψ' Φ'' Ψ'' κ μ t P K n
      ((QuotientAddGroup.quotientKerEquivRange
        (coefficientHomologyReadout Φ' Ψ' κ P K n)).symm
        (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n
          (QuotientAddGroup.mk x))) = _
  rw [coefficientArrow_epic_source_range_factor_mk]
  have hq : (QuotientAddGroup.quotientKerEquivRange
      (coefficientHomologyReadout Φ' Ψ' κ P K n)).symm
        ((coefficientHomologyReadout Φ' Ψ' κ P K n).rangeRestrict x) =
      QuotientAddGroup.mk x :=
    (QuotientAddGroup.quotientKerEquivRange
      (coefficientHomologyReadout Φ' Ψ' κ P K n)).symm_apply_apply (QuotientAddGroup.mk x)
  rw [hq]
  simp only [coefficientArrow_epic_source_range_factor_mk]

end Composition

end CochainComplex.HomComplex
