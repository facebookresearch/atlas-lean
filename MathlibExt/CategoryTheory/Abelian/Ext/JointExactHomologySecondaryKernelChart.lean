/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyTwoStageSequence

/-!
# Earned secondary chart on the actual primary-projection kernel

Corestricting the proved residual inclusion gives a bijective linear map onto
the actual primary kernel. Its native inverse is the secondary class map on
that kernel, not an assumed map on the entire joint cokernel. Both directions
retain original class values, and secondary zero is exactly joint class zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual residual inclusion corestricts to the original primary-projection kernel.**
For coefficient ring `A`, actual `F,G,r,S,m`, the native kernel vector retains
the actual joint class of the residual source and its proved primary-zero predicate.

Source: earned primary zero on the actual residual inclusion and native linear corestriction.
-/
def jointExactHomologyResidualToPrimaryKernel :
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) →ₗ[A]
    (jointExactHomologyPrimaryProjection F G r S m).ker :=
  LinearMap.codRestrict _ (jointExactHomologyResidualInclusion F G r S m)
    (jointExactHomologyPrimaryProjection_inclusion F G r S m)

/-- **The actual corestricted residual inclusion is injective.**
For coefficient ring `A`, actual `F,G,r,S,m`, equality of its primary-kernel
vectors is equality of their original joint values under the proved injective residual inclusion.

Source: actual residual inclusion injectivity and native subtype value equality.
-/
theorem jointExactHomologyResidualToPrimaryKernel_injective :
    Function.Injective (jointExactHomologyResidualToPrimaryKernel F G r S m) := by
  intro x y hxy
  exact jointExactHomologyResidualInclusion_injective F G r S m (congrArg Subtype.val hxy)

/-- **The actual corestricted residual inclusion is onto the full original primary kernel.**
For coefficient ring `A`, actual `F,G,r,S,m`, each primary-kernel vector belongs
to the proved residual image, and its actual range witness gives the required original preimage.

Source: earned residual-inclusion image/primary-kernel equality.
-/
theorem jointExactHomologyResidualToPrimaryKernel_surjective :
    Function.Surjective (jointExactHomologyResidualToPrimaryKernel F G r S m) := by
  intro q
  have hm : q.val ∈ (jointExactHomologyResidualInclusion F G r S m).range := by
    rw [jointExactHomologyResidualInclusion_range]
    exact q.property
  obtain ⟨x, hx⟩ := hm
  refine ⟨x, ?_⟩
  apply Subtype.ext
  exact hx

/-- **The actual residual quotient is the original primary-projection kernel.**
For coefficient ring `A`, actual `F,G,r,S,m`, the native linear equivalence is
earned from the proved bijective corestriction, with no global left lifting assumption.

Source: actual corestricted residual bijectivity and native `LinearEquiv.ofBijective`.
-/
def jointExactHomologySecondaryKernelEquiv :
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) ≃ₗ[A]
    (jointExactHomologyPrimaryProjection F G r S m).ker :=
  LinearEquiv.ofBijective (jointExactHomologyResidualToPrimaryKernel F G r S m)
    ⟨jointExactHomologyResidualToPrimaryKernel_injective F G r S m,
      jointExactHomologyResidualToPrimaryKernel_surjective F G r S m⟩

/-- **The earned secondary kernel chart retains the actual residual inclusion value.**
For coefficient ring `A`, actual `F,G,r,S,m,q`, its primary-kernel value is
the actual residual inclusion of `q` in the original joint cokernel.

Source: the native bijective-corestriction chart and its actual original linear map.
-/
theorem jointExactHomologySecondaryKernelEquiv_val
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    (jointExactHomologySecondaryKernelEquiv F G r S m q).val =
      jointExactHomologyResidualInclusion F G r S m q := rfl

/-- **The actual primary-kernel vector has its earned secondary residual class.**
For coefficient ring `A`, actual `F,G,r,S,m`, the secondary map is the inverse
of the proved primary-kernel chart, defined only on the actual primary kernel.

Source: earned native secondary kernel equivalence and its actual inverse linear map.
-/
def jointExactHomologySecondaryClass : (jointExactHomologyPrimaryProjection F G r S m).ker →ₗ[A]
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :=
  (jointExactHomologySecondaryKernelEquiv F G r S m).symm.toLinearMap

/-- **Including the earned secondary class recovers the actual original joint class.**
For coefficient ring `A`, actual `F,G,r,S,m,q` in the primary kernel, the two
actual native inverse routes retain its original joint cokernel value `q.val`.

Source: earned secondary kernel equivalence inverse equation and actual inclusion value.
-/
theorem jointExactHomologySecondaryClass_inclusion
    (q : (jointExactHomologyPrimaryProjection F G r S m).ker) :
    jointExactHomologyResidualInclusion F G r S m (jointExactHomologySecondaryClass F G r S m q) =
      q.val := by
  exact congrArg Subtype.val ((jointExactHomologySecondaryKernelEquiv F G r S m).apply_symm_apply q)

/-- **The actual secondary class is zero precisely when the original joint class is zero.**
For coefficient ring `A`, actual `F,G,r,S,m,q` in the primary kernel, secondary
zero is detected by the proved residual inclusion, with no left-surjectivity premise.

Source: actual secondary inclusion identity and native primary-kernel subtype equality.
-/
theorem jointExactHomologySecondaryClass_zero_iff
    (q : (jointExactHomologyPrimaryProjection F G r S m).ker) :
    jointExactHomologySecondaryClass F G r S m q = 0 ↔ q.val = 0 := by
  constructor
  · intro hq
    have hz := congrArg (jointExactHomologyResidualInclusion F G r S m) hq
    rw [jointExactHomologySecondaryClass_inclusion, map_zero] at hz
    exact hz
  · intro hq
    have hz : q = 0 := Subtype.ext hq
    rw [hz, map_zero]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
