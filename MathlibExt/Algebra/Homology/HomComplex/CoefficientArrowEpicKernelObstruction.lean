/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEpicSourceKernelDescent

/-!
# The actual kernel obstruction of an epic-source coefficient quotient

The native compared-image factor is surjective. Its kernel is exactly the image
of the compared original kernel in the first quotient. Thus its injectivity is
equivalent to equality of the two actual original kernels, even when no target
retraction is supplied. These are criteria for the specified native map, not
premises constructing a comparison isomorphism.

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
  (P : C) (K : CochainComplex C ℤ) (n : ℤ) [Epi (s.left.app P)]

/-- **The actual compared-image factor vanishes on exactly the compared original kernel.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$ with epic $s_L(P)$, arbitrary $P$, integer complex $K$,
$n\in\mathbb Z$ and original class $x$. The specified native factor satisfies
$F_s([x])=0\iff r_\kappa(x)=0$. Its actual native range value gives both
directions, without exactness or projectivity.

Source: derived here. -/
lemma coefficientArrow_epic_factor_mk_eq_zero_iff
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n
        (QuotientAddGroup.mk x) = 0 ↔
      coefficientHomologyReadout Φ' Ψ' κ P K n x = 0 := by
  constructor
  · intro h
    exact congrArg (fun w => w.val) h
  · intro h
    apply Subtype.ext
    exact h

/-- **The actual factor kernel is the compared original kernel projected to the first quotient.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$ with epic $s_L(P)$, arbitrary $P$, integer complex $K$
and $n\in\mathbb Z$, let $q_\tau$ be the native quotient projection.
Then $\ker F_s=q_\tau(\ker r_\kappa)$ as native additive subgroups of the
original quotient by $\ker r_\tau$. Actual original quotient representatives
and the preceding characteristic prove this obstruction formula.

Source: derived here. -/
lemma coefficientArrow_epic_factor_kernel :
    (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n).ker =
      (coefficientHomologyReadout Φ' Ψ' κ P K n).ker.map
        (QuotientAddGroup.mk' (coefficientHomologyReadout Φ Ψ τ P K n).ker) := by
  ext z
  constructor
  · intro hz
    refine Quotient.inductionOn z (fun x hx => ?_) hz
    change coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n
      (QuotientAddGroup.mk x) = 0 at hx
    refine ⟨x, ?_, rfl⟩
    exact (coefficientArrow_epic_factor_mk_eq_zero_iff Φ Ψ Φ' Ψ' τ κ s P K n x).1 hx
  · rintro ⟨x, hx, rfl⟩
    exact (coefficientArrow_epic_factor_mk_eq_zero_iff Φ Ψ Φ' Ψ' τ κ s P K n x).2 hx

/-- **Actual original-kernel equality is precisely injectivity of the epic-source image factor.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$ with epic $s_L(P)$, arbitrary $P$, integer complex $K$
and $n\in\mathbb Z$. The specified native factor is injective if and only if
$\ker r_\tau=\ker r_\kappa$. The forward implication reads an original
quotient class killed by the compared readout; the reverse implication reads the
original difference of two equal compared images. No target-retraction premise
is imposed on this criterion.

Source: derived here. -/
lemma coefficientArrow_epic_factor_injective_iff_kernel_eq :
    Function.Injective (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n) ↔
      (coefficientHomologyReadout Φ Ψ τ P K n).ker =
        (coefficientHomologyReadout Φ' Ψ' κ P K n).ker := by
  constructor
  · intro h
    apply le_antisymm (coefficientArrow_epic_source_kernel_le Φ Ψ Φ' Ψ' τ κ s P K n)
    intro x hx
    have hf : coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n
        (QuotientAddGroup.mk x) =
        coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n 0 := by
      rw [map_zero]
      exact (coefficientArrow_epic_factor_mk_eq_zero_iff Φ Ψ Φ' Ψ' τ κ s P K n x).2 hx
    exact (QuotientAddGroup.eq_zero_iff x).1 (h hf)
  · intro hk z z' h
    refine Quotient.inductionOn₂ z z' (fun x y h => ?_) h
    have hh : coefficientHomologyReadout Φ' Ψ' κ P K n x =
        coefficientHomologyReadout Φ' Ψ' κ P K n y := congrArg (fun w => w.val) h
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [hk]
    change coefficientHomologyReadout Φ' Ψ' κ P K n (x - y) = 0
    simp only [map_sub, hh, sub_self]

/-- **Actual original-kernel equality is precisely bijectivity onto the compared image.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$ with epic $s_L(P)$, arbitrary $P$, integer complex $K$
and $n\in\mathbb Z$, the specified native factor is bijective onto
$\operatorname{range}(r_\kappa)$ if and only if the two actual original kernels
are equal. Its original range witnesses supply surjectivity independently;
the preceding criterion supplies exactly the remaining injectivity condition.

Source: derived here. -/
lemma coefficientArrow_epic_factor_bijective_iff_kernel_eq :
    Function.Bijective (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n) ↔
      (coefficientHomologyReadout Φ Ψ τ P K n).ker =
        (coefficientHomologyReadout Φ' Ψ' κ P K n).ker :=
  ⟨fun h => (coefficientArrow_epic_factor_injective_iff_kernel_eq
      Φ Ψ Φ' Ψ' τ κ s P K n).1 h.1,
    fun h => ⟨(coefficientArrow_epic_factor_injective_iff_kernel_eq
      Φ Ψ Φ' Ψ' τ κ s P K n).2 h,
      coefficientArrow_epic_source_range_factor_surjective Φ Ψ Φ' Ψ' τ κ s P K n⟩⟩

end CochainComplex.HomComplex
