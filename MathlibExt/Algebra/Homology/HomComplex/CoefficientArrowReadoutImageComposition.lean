/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowActualReadoutImages

/-!
# Actual split coefficient-arrow composition on native readout images

Composing actual natural sections and retractions gives the inverse equations for
the composite coefficient-arrow square. The explicit range maps then compose in
their native order. Every range element has an original class witness, so its
characteristic proves the composition without a comparison factory for the larger
Hom groups or a presumed original lift of arbitrary mapped morphisms.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ Φ' Ψ' Φ'' Ψ'' : C ⥤ D)
  [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive] [Φ''.Additive] [Ψ''.Additive]
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ') (μ : Φ'' ⟶ Ψ'')
  (s : Arrow.mk τ ⟶ Arrow.mk κ) (t : Arrow.mk κ ⟶ Arrow.mk μ)
  (us : Φ' ⟶ Φ) (ut : Φ'' ⟶ Φ') (vs : Ψ' ⟶ Ψ) (vt : Ψ'' ⟶ Ψ')
  (hus : us ≫ s.left = 𝟙 Φ') (hut : ut ≫ t.left = 𝟙 Φ'')
  (hvs : s.right ≫ vs = 𝟙 Ψ) (hvt : t.right ≫ vt = 𝟙 Ψ')

include hus hut hvs hvt

/-- **Actual natural source sections compose for the native coefficient-arrow square.**
Fix abelian $C,D$ with independent worlds, six additive coefficient functors,
native $s:\tau\to\kappa$, $t:\kappa\to\mu$, and actual source sections
$u_s,u_t$ with $u_s;s_L=\mathrm{id}$ and $u_t;t_L=\mathrm{id}$,
and target retractions $v_s,v_t$ with $s_R;v_s=t_R;v_t=\mathrm{id}$.
Then $(u_t;u_s);(s;t)_L=\mathrm{id}$.
The native arrow component composition and actual inverse equations prove the result.

Source: derived here. -/
lemma coefficientArrowSplit_composite_source :
    (ut ≫ us) ≫ (s ≫ t).left = 𝟙 Φ'' := by
  rw [Arrow.comp_left, Category.assoc,
    ← Category.assoc us s.left t.left, hus, Category.id_comp, hut]

/-- **Actual natural target retractions compose in their native inverse order.**
For abelian $C,D$ with independent worlds, six additive coefficient functors,
native $s:\tau\to\kappa$, $t:\kappa\to\mu$, and actual target retractions
$v_s,v_t$ with $s_R;v_s=\mathrm{id}$ and $t_R;v_t=\mathrm{id}$,
and source sections $u_s,u_t$ with $u_s;s_L=u_t;t_L=\mathrm{id}$,
one has $(s;t)_R;(v_t;v_s)=\mathrm{id}$.
The native arrow components retain the actual retraction order.

Source: derived here. -/
lemma coefficientArrowSplit_composite_target :
    (s ≫ t).right ≫ (vt ≫ vs) = 𝟙 Ψ := by
  rw [Arrow.comp_right, Category.assoc,
    ← Category.assoc t.right vt vs, hvt, Category.id_comp, hvs]

variable (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **The actual forward readout range maps compose in their coefficient-arrow order.**
Fix abelian $C,D$ with independent worlds, six additive coefficient functors,
native split squares $s:\tau\to\kappa$, $t:\kappa\to\mu$ with their actual
sections and retractions, arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$.
The explicit native range map for $t$ composed with that for $s$ equals the
range map for $s;t$ with section $u_t;u_s$ and retraction $v_t;v_s$.
An actual original class witness for each range element proves the composition.

Source: derived here. -/
lemma coefficientArrowReadout_forward_range_composition :
    (coefficientArrowReadout_forward_range Φ' Ψ' Φ'' Ψ'' κ μ t ut vt hut hvt P K n).comp
        (coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s us vs hus hvs P K n) =
      coefficientArrowReadout_forward_range Φ Ψ Φ'' Ψ'' τ μ (s ≫ t) (ut ≫ us) (vt ≫ vs)
        (coefficientArrowSplit_composite_source Φ Ψ Φ' Ψ' Φ'' Ψ'' τ κ μ s t
          us ut vs vt hus hut hvs hvt)
        (coefficientArrowSplit_composite_target Φ Ψ Φ' Ψ' Φ'' Ψ'' τ κ μ s t
          us ut vs vt hus hut hvs hvt) P K n := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = (coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x := by
    apply Subtype.ext
    exact hx.symm
  rw [hz]
  change coefficientArrowReadout_forward_range Φ' Ψ' Φ'' Ψ'' κ μ t ut vt hut hvt P K n
      (coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s us vs hus hvs P K n
        ((coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x)) = _
  rw [coefficientArrowReadout_forward_range_original,
    coefficientArrowReadout_forward_range_original,
    coefficientArrowReadout_forward_range_original]

/-- **The actual backward readout image maps retain the native inverse composition order.**
For abelian $C,D$ with independent worlds, six additive coefficient functors,
native split $s:\tau\to\kappa$, $t:\kappa\to\mu$, their actual inverse data,
arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$, the backward map for
$s$ after the backward map for $t$ equals the backward map of $s;t$.
Every compared range element has an original class witness, and the native
backward characteristics recover that same class image.

Source: derived here. -/
lemma coefficientArrowReadout_backward_range_composition :
    (coefficientArrowReadout_backward_range Φ Ψ Φ' Ψ' τ κ s us vs hus hvs P K n).comp
        (coefficientArrowReadout_backward_range Φ' Ψ' Φ'' Ψ'' κ μ t ut vt hut hvt P K n) =
      coefficientArrowReadout_backward_range Φ Ψ Φ'' Ψ'' τ μ (s ≫ t) (ut ≫ us) (vt ≫ vs)
        (coefficientArrowSplit_composite_source Φ Ψ Φ' Ψ' Φ'' Ψ'' τ κ μ s t
          us ut vs vt hus hut hvs hvt)
        (coefficientArrowSplit_composite_target Φ Ψ Φ' Ψ' Φ'' Ψ'' τ κ μ s t
          us ut vs vt hus hut hvs hvt) P K n := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = (coefficientHomologyReadout Φ'' Ψ'' μ P K n).rangeRestrict x := by
    apply Subtype.ext
    exact hx.symm
  rw [hz]
  change coefficientArrowReadout_backward_range Φ Ψ Φ' Ψ' τ κ s us vs hus hvs P K n
      (coefficientArrowReadout_backward_range Φ' Ψ' Φ'' Ψ'' κ μ t ut vt hut hvt P K n
        ((coefficientHomologyReadout Φ'' Ψ'' μ P K n).rangeRestrict x)) = _
  rw [coefficientArrowReadout_backward_range_original,
    coefficientArrowReadout_backward_range_original,
    coefficientArrowReadout_backward_range_original]

end CochainComplex.HomComplex
