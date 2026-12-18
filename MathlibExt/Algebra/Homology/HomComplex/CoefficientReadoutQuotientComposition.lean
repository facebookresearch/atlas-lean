/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutMixedRangeNaturality

/-!
# Original identity and composition on coefficient kernel quotients

The native quotient descent retains the identity and ordered composition of the
original source-complex maps. The native kernel lift is injective, so its actual
readout characteristic proves these quotient equations. No comparison of larger
mapped Hom groups or separately chosen quotient inverse enters the construction.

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

/-- **The native coefficient kernel quotient retains the original identity maps.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
$\tau:\Phi\to\Psi$, original projective $P$, integer complex $K$ and
$n\in\mathbb Z$. The native kernel-quotient map for
$\mathrm{id}_P,\mathrm{id}_K$ is the additive identity. Native kernel-lift
injectivity and its original readout characteristic earn this equality.

Source: derived here. -/
lemma coefficientReadout_source_complex_quotient_id (P : C) [Projective P]
    (K : CochainComplex C ℤ) (n : ℤ) :
    coefficientReadout_source_complex_quotient Φ Ψ τ (𝟙 P) (𝟙 K) n =
      AddMonoidHom.id (CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
        (coefficientHomologyReadout Φ Ψ τ P K n).ker) := by
  apply AddMonoidHom.ext
  intro z
  apply QuotientAddGroup.kerLift_injective (coefficientHomologyReadout Φ Ψ τ P K n)
  refine Quotient.inductionOn z ?_
  intro x
  change QuotientAddGroup.kerLift (coefficientHomologyReadout Φ Ψ τ P K n)
      (coefficientReadout_source_complex_quotient Φ Ψ τ (𝟙 P) (𝟙 K) n
        (QuotientAddGroup.mk x)) = _
  simp only [coefficientReadout_source_complex_quotient_readout_mk,
    QuotientAddGroup.kerLift_mk, Functor.map_id, HomologicalComplex.homologyMap_id,
    Category.id_comp, Category.comp_id]

/-- **The native kernel quotient retains ordered original source-complex composition.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P'',P',P$, $g_1:P'\to P$,
$g_2:P''\to P'$, integer complexes $K,L,M$, $q_1:K\to L$,
$q_2:L\to M$ and $n\in\mathbb Z$, the two native kernel-quotient maps
compose to the map for $g_2;g_1$ and $q_1;q_2$.
The actual readout rectangle and native kernel-lift injectivity preserve both orders.

Source: derived here. -/
lemma coefficientReadout_source_complex_quotient_comp
    {P P' P'' : C} [Projective P] [Projective P'] [Projective P'']
    {K L M : CochainComplex C ℤ} (g₁ : P' ⟶ P) (g₂ : P'' ⟶ P')
    (q₁ : K ⟶ L) (q₂ : L ⟶ M) (n : ℤ) :
    (coefficientReadout_source_complex_quotient Φ Ψ τ g₂ q₂ n).comp
        (coefficientReadout_source_complex_quotient Φ Ψ τ g₁ q₁ n) =
      coefficientReadout_source_complex_quotient Φ Ψ τ (g₂ ≫ g₁) (q₁ ≫ q₂) n := by
  apply AddMonoidHom.ext
  intro z
  apply QuotientAddGroup.kerLift_injective (coefficientHomologyReadout Φ Ψ τ P'' M n)
  refine Quotient.inductionOn z ?_
  intro x
  change QuotientAddGroup.kerLift (coefficientHomologyReadout Φ Ψ τ P'' M n)
      (coefficientReadout_source_complex_quotient Φ Ψ τ g₂ q₂ n
        (coefficientReadout_source_complex_quotient Φ Ψ τ g₁ q₁ n
          (QuotientAddGroup.mk x))) = _
  simp only [coefficientReadout_source_complex_quotient_mk, QuotientAddGroup.kerLift_mk,
    coefficientReadout_source_complex_rectangle, Functor.map_comp,
    HomologicalComplex.homologyMap_comp, Category.assoc]

end CochainComplex.HomComplex
