/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutSourceComplexQuotients
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowNativeQuotientFactors

/-!
# Mixed naturality of actual coefficient readout ranges

The original source-complex range maps retain identity and ordered composition.
They commute with the actual forward and backward split-arrow image maps, and
with the native quotient factor into the compared image. The equations concern
specified image maps and original class generators; they assume neither fullness
nor projectivity of a mapped source.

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
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ] (τ : Φ ⟶ Ψ)

/-- **The actual readout range map retains original source and complex identities.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
$\tau:\Phi\to\Psi$, original projective $P$, integer complex $K$ and
$n\in\mathbb Z$. The range map for $\mathrm{id}_P,\mathrm{id}_K$ is the
identity on $\operatorname{range}(r_{P,K,n})$. Native functor and homology
identities determine the actual morphism on each range element.

Source: derived here. -/
lemma coefficientReadout_source_complex_range_id (P : C) [Projective P]
    (K : CochainComplex C ℤ) (n : ℤ) :
    coefficientReadout_source_complex_range Φ Ψ τ (𝟙 P) (𝟙 K) n =
      AddMonoidHom.id (coefficientHomologyReadout Φ Ψ τ P K n).range := by
  apply AddMonoidHom.ext
  intro z
  apply Subtype.ext
  change (Φ.map (𝟙 P) ≫ z.val) ≫
    HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map (𝟙 K)) n = z.val
  simp only [Functor.map_id, HomologicalComplex.homologyMap_id,
    Category.id_comp, Category.comp_id]

/-- **The actual readout ranges retain ordered original source-complex composition.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P'',P',P$, maps $g_1:P'\to P$,
$g_2:P''\to P'$, integer complexes $K,L,M$, maps $q_1:K\to L$,
$q_2:L\to M$ and $n\in\mathbb Z$, the two range maps compose to the
range map for $g_2;g_1$ and $q_1;q_2$. Source composition is contravariant,
while the original complex composition retains its covariant order.

Source: derived here. -/
lemma coefficientReadout_source_complex_range_comp
    {P P' P'' : C} [Projective P] [Projective P'] [Projective P'']
    {K L M : CochainComplex C ℤ} (g₁ : P' ⟶ P) (g₂ : P'' ⟶ P')
    (q₁ : K ⟶ L) (q₂ : L ⟶ M) (n : ℤ) :
    (coefficientReadout_source_complex_range Φ Ψ τ g₂ q₂ n).comp
        (coefficientReadout_source_complex_range Φ Ψ τ g₁ q₁ n) =
      coefficientReadout_source_complex_range Φ Ψ τ (g₂ ≫ g₁) (q₁ ≫ q₂) n := by
  apply AddMonoidHom.ext
  intro z
  apply Subtype.ext
  change (Φ.map g₂ ≫ ((Φ.map g₁ ≫ z.val) ≫
      HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q₁) n)) ≫
      HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q₂) n =
    (Φ.map (g₂ ≫ g₁) ≫ z.val) ≫
      HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map (q₁ ≫ q₂)) n
  simp only [Functor.map_comp, HomologicalComplex.homologyMap_comp, Category.assoc]

section Split

variable (Φ' Ψ' : C ⥤ D) [Φ'.Additive] [Ψ'.Additive]
  [PreservesFiniteLimits Ψ'] [PreservesFiniteColimits Ψ'] (κ : Φ' ⟶ Ψ')
  (s : Arrow.mk τ ⟶ Arrow.mk κ) (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
  (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
  {P P' : C} [Projective P] [Projective P'] {K L : CochainComplex C ℤ}
  (g : P' ⟶ P) (q : K ⟶ L) (n : ℤ)

include hu hv

/-- **Forward split-image transport commutes with the actual source-complex range map.**
Fix abelian $C,D$ with independent worlds, four additive coefficients with exact
targets $\Psi,\Psi'$, native $s:\tau\to\kappa$ and actual sections/retractions
$u;s_L=\mathrm{id}$, $s_R;v=\mathrm{id}$. For original projective $P',P$,
$g:P'\to P$, $q:K\to L$ and $n\in\mathbb Z$, forward image transport
after the $\tau$ range map equals the $\kappa$ range map after forward transport.
Each actual range element has an original class witness proving this square.

Source: derived here. -/
lemma coefficientReadout_forward_range_source_complex :
    (coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P' L n).comp
        (coefficientReadout_source_complex_range Φ Ψ τ g q n) =
      (coefficientReadout_source_complex_range Φ' Ψ' κ g q n).comp
        (coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n) := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = (coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x := by
    apply Subtype.ext
    exact hx.symm
  rw [hz]
  simp only [AddMonoidHom.comp_apply, coefficientReadout_source_complex_range_original,
    coefficientArrowReadout_forward_range_original]

/-- **Backward split-image transport commutes with the actual source-complex range map.**
For abelian $C,D$ with independent worlds, additive coefficients with exact targets,
native split $s:\tau\to\kappa$ and actual $u,v$, original projective $P',P$,
$g:P'\to P$, $q:K\to L$ and $n\in\mathbb Z$, backward transport after
the $\kappa$ range map equals the $\tau$ range map after backward transport.
The actual compared range witness and original readout characteristics prove the
equation, without a comparison of the larger Hom groups.

Source: derived here. -/
lemma coefficientReadout_backward_range_source_complex :
    (coefficientArrowReadout_backward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P' L n).comp
        (coefficientReadout_source_complex_range Φ' Ψ' κ g q n) =
      (coefficientReadout_source_complex_range Φ Ψ τ g q n).comp
        (coefficientArrowReadout_backward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n) := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = (coefficientHomologyReadout Φ' Ψ' κ P K n).rangeRestrict x := by
    apply Subtype.ext
    exact hx.symm
  rw [hz]
  simp only [AddMonoidHom.comp_apply, coefficientReadout_source_complex_range_original,
    coefficientArrowReadout_backward_range_original]

/-- **The native compared-image quotient factor retains the source-complex square.**
Fix abelian $C,D$ with independent worlds, four additive coefficients with exact
targets, native split $s:\tau\to\kappa$ and original projective sources/maps
$g:P'\to P$, $q:K\to L$, $n\in\mathbb Z$. The compared-image factor
after the original $\tau$ kernel-quotient map equals the $\kappa$ range map
after the compared-image factor. Native quotient induction reduces the equation
to the same actual original class $q_*g^*x$.

Source: derived here. -/
lemma coefficientReadout_compared_range_quotient_source_complex :
    (coefficientArrowReadout_compared_range_quotient_factor
        Φ Ψ Φ' Ψ' τ κ s u v hu hv P' L n).comp
        (coefficientReadout_source_complex_quotient Φ Ψ τ g q n) =
      (coefficientReadout_source_complex_range Φ' Ψ' κ g q n).comp
        (coefficientArrowReadout_compared_range_quotient_factor
          Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n) := by
  apply AddMonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  simp only [AddMonoidHom.comp_apply, coefficientReadout_source_complex_quotient_mk,
    coefficientArrowReadout_compared_range_quotient_factor_mk,
    coefficientReadout_source_complex_range_original]

end Split

end CochainComplex.HomComplex
