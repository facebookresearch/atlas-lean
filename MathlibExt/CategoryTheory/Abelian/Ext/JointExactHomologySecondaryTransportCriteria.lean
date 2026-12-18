/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyTwoStageFunctor

/-!
# Actual kernels and detection of original secondary transport

The earned secondary class square compares the actual primary-kernel map with
the original residual quotient map. It gives a native equivalence of their
kernels, retaining original class values. Zero, injectivity, and surjectivity
of those actual maps correspond through the proved secondary charts; no
expected comparison isomorphism or global left-surjective premise is used.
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
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **The actual secondary class map restricts to the original transport kernel.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, a primary-kernel vector
killed by its original map has a secondary class killed by the actual residual quotient map.

Source: earned secondary class naturality and native linear kernel corestriction.
-/
def jointExactHomologySecondaryTransportKernelMap :
    (jointExactHomologyPrimaryKernelMap F G r b m).ker →ₗ[A]
      (jointExactHomologyResidualMap F G r b m).ker :=
  LinearMap.codRestrict _
    ((jointExactHomologySecondaryClass F G r S m).comp
      (jointExactHomologyPrimaryKernelMap F G r b m).ker.subtype)
    (fun q => by
      change jointExactHomologyResidualMap F G r b m
        (jointExactHomologySecondaryClass F G r S m q.val) = 0
      rw [← jointExactHomologySecondaryClass_naturality, q.property, map_zero])

/-- **The actual secondary kernel chart gives the original inverse transport-kernel map.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, a killed residual quotient
vector maps to the actual primary-kernel chart and is killed by original primary-kernel transport.

Source: earned secondary kernel-chart naturality and native original kernel corestriction.
-/
def jointExactHomologySecondaryTransportKernelInv :
    (jointExactHomologyResidualMap F G r b m).ker →ₗ[A]
      (jointExactHomologyPrimaryKernelMap F G r b m).ker :=
  LinearMap.codRestrict _
    ((jointExactHomologySecondaryKernelEquiv F G r S m).toLinearMap.comp
      (jointExactHomologyResidualMap F G r b m).ker.subtype)
    (fun q => by
      change jointExactHomologyPrimaryKernelMap F G r b m
        (jointExactHomologySecondaryKernelEquiv F G r S m q.val) = 0
      rw [jointExactHomologySecondaryKernelEquiv_naturality, q.property, map_zero])

/-- **The actual primary-kernel transport kernel is the original residual transport kernel.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, the native linear equivalence
uses the earned secondary chart and its inverse on the actual two map kernels.

Source: original restricted secondary maps and the actual native inverse chart equations.
-/
def jointExactHomologySecondaryTransportKernelEquiv :
    (jointExactHomologyPrimaryKernelMap F G r b m).ker ≃ₗ[A]
      (jointExactHomologyResidualMap F G r b m).ker where
  toFun := jointExactHomologySecondaryTransportKernelMap F G r b m
  invFun := jointExactHomologySecondaryTransportKernelInv F G r b m
  left_inv q := by
    apply Subtype.ext
    exact (jointExactHomologySecondaryKernelEquiv F G r S m).apply_symm_apply q.val
  right_inv q := by
    apply Subtype.ext
    exact (jointExactHomologySecondaryKernelEquiv F G r S m).symm_apply_apply q.val
  map_add' x y := (jointExactHomologySecondaryTransportKernelMap F G r b m).map_add x y
  map_smul' a x := (jointExactHomologySecondaryTransportKernelMap F G r b m).map_smul a x

/-- **The actual transport-kernel equivalence retains the original secondary class value.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, its residual-kernel value
is the earned secondary class of the original primary-kernel vector.

Source: actual restricted secondary map in the native transport-kernel equivalence.
-/
theorem jointExactHomologySecondaryTransportKernelEquiv_val
    (q : (jointExactHomologyPrimaryKernelMap F G r b m).ker) :
    (jointExactHomologySecondaryTransportKernelEquiv F G r b m q).val =
      jointExactHomologySecondaryClass F G r S m q.val := rfl

/-- **Original primary-kernel transport zero is actual residual transport zero
of the secondary class.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, the earned target secondary
chart detects whether the original primary-kernel image vanishes.

Source: actual secondary naturality and the earned secondary class zero criterion.
-/
theorem jointExactHomologyPrimaryKernelMap_zero_iff_secondary
    (q : (jointExactHomologyPrimaryProjection F G r S m).ker) :
    jointExactHomologyPrimaryKernelMap F G r b m q = 0 ↔
      jointExactHomologyResidualMap F G r b m (jointExactHomologySecondaryClass F G r S m q) =
        0 := by
  constructor
  · intro hq
    rw [← jointExactHomologySecondaryClass_naturality, hq, map_zero]
  · intro hq
    have hz : jointExactHomologySecondaryClass F G r T m
        (jointExactHomologyPrimaryKernelMap F G r b m q) = 0 :=
      (jointExactHomologySecondaryClass_naturality F G r b m q).trans hq
    apply Subtype.ext
    exact (jointExactHomologySecondaryClass_zero_iff F G r T m _).mp hz

/-- **Original primary-kernel map injectivity is actual residual quotient-map injectivity.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, the proved source and target
secondary charts identify both maps, with their original class values retained.

Source: earned secondary chart naturality and native actual chart injectivity.
-/
theorem jointExactHomologyPrimaryKernelMap_injective_iff_residual :
    Function.Injective (jointExactHomologyPrimaryKernelMap F G r b m) ↔
      Function.Injective (jointExactHomologyResidualMap F G r b m) := by
  constructor
  · intro hk x y hxy
    apply (jointExactHomologySecondaryKernelEquiv F G r S m).injective
    apply hk
    rw [jointExactHomologySecondaryKernelEquiv_naturality,
      jointExactHomologySecondaryKernelEquiv_naturality, hxy]
  · intro hr x y hxy
    apply (jointExactHomologySecondaryKernelEquiv F G r S m).symm.injective
    apply hr
    exact (jointExactHomologySecondaryClass_naturality F G r b m x).symm.trans
      ((congrArg (jointExactHomologySecondaryClass F G r T m) hxy).trans
        (jointExactHomologySecondaryClass_naturality F G r b m y))

/-- **Original primary-kernel map surjectivity is actual residual quotient-map surjectivity.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, a target chart vector gives
an original source preimage along either actual map and then the earned inverse chart.

Source: actual secondary chart naturality and its native original inverse equations.
-/
theorem jointExactHomologyPrimaryKernelMap_surjective_iff_residual :
    Function.Surjective (jointExactHomologyPrimaryKernelMap F G r b m) ↔
      Function.Surjective (jointExactHomologyResidualMap F G r b m) := by
  constructor
  · intro hk y
    obtain ⟨x, hx⟩ := hk (jointExactHomologySecondaryKernelEquiv F G r T m y)
    refine ⟨jointExactHomologySecondaryClass F G r S m x, ?_⟩
    exact (jointExactHomologySecondaryClass_naturality F G r b m x).symm.trans
      ((congrArg (jointExactHomologySecondaryClass F G r T m) hx).trans
        ((jointExactHomologySecondaryKernelEquiv F G r T m).symm_apply_apply y))
  · intro hr y
    obtain ⟨x, hx⟩ := hr (jointExactHomologySecondaryClass F G r T m y)
    refine ⟨jointExactHomologySecondaryKernelEquiv F G r S m x, ?_⟩
    rw [jointExactHomologySecondaryKernelEquiv_naturality, hx]
    exact (jointExactHomologySecondaryKernelEquiv F G r T m).apply_symm_apply y

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
