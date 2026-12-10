/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Sequential.FinsuppShift
public import MathlibExt.CategoryTheory.Abelian.RightDerived.LinearEndomorphismTower

/-!
# Nonzero first derived limits of finitely supported shift towers

The original prepend-zero shift has zero inverse limit. Every nonzero
coefficient nevertheless gives a nonzero class in its standard difference
cokernel and in its actual first right-derived limit. The classes form
an injective linear map from the coefficient module and are natural for
coefficient maps. Nonvanishing uses finite support of a proposed preimage.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open LinearMap.SequentialFinsupp

namespace CategoryTheory.Limits.FinsuppShift

universe u

variable {R M N : Type u} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{u} R) :=
  CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev shiftTower : ℕᵒᵖ ⥤ ModuleCat.{u} R :=
  LinearEndomorphismTower.tower (vectorShift (R := R) (M := M))

def basisProduct : M →ₗ[R] sequentialProduct (shiftTower (R := R) (M := M)) :=
  (LinearEndomorphismTower.productIso (vectorShift (R := R) (M := M))).hom.hom.comp
    (LinearMap.pi (fun _ : ℕ => Finsupp.lsingle 0))

@[simp]
theorem basisProduct_projection (m : M) (n : ℕ) :
    (Pi.π (fun n : ℕ => (shiftTower (R := R) (M := M)).obj (op n)) n).hom
      (basisProduct (R := R) m) = firstBasisVector m := by
  change ((LinearEndomorphismTower.productIso (vectorShift (R := R) (M := M))).hom ≫
    Pi.π (fun n : ℕ => (shiftTower (R := R) (M := M)).obj (op n)) n).hom
      (constantFirstBasisVector m) = firstBasisVector m
  rw [LinearEndomorphismTower.productIso_projection]
  rfl

def limOneBasis : M →ₗ[R] sequentialLimOne (shiftTower (R := R) (M := M)) :=
  (sequentialLimOneπ (shiftTower (R := R) (M := M))).hom.comp basisProduct

def rightDerivedBasis : M →ₗ[R]
    ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).obj
      (shiftTower (R := R) (M := M)) :=
  (sequentialRightDerivedOneπ (shiftTower (R := R) (M := M))).hom.comp basisProduct

def differenceCokernelBasis (m : M) :
    cokernel (LinearEndomorphismTower.differenceMorphism
      (vectorShift (R := R) (M := M))) :=
  (cokernel.π (LinearEndomorphismTower.differenceMorphism
    (vectorShift (R := R) (M := M)))).hom (constantFirstBasisVector m)

theorem differenceCokernelBasis_ne_zero (m : M) (hm : m ≠ 0) :
    differenceCokernelBasis (R := R) m ≠ 0 := by
  intro h
  have hq : (LinearMap.range (standardDifference (R := R))).mkQ
      (constantFirstBasisVector m) = 0 := by
    have hh := congrArg (fun z =>
      (ModuleCat.cokernelIsoRangeQuotient (LinearEndomorphismTower.differenceMorphism
        (vectorShift (R := R) (M := M)))).hom.hom z) h
    simpa only [differenceCokernelBasis, ← ModuleCat.comp_apply,
      ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom, ModuleCat.ofHom_apply,
      map_zero] using hh
  have hr : constantFirstBasisVector m ∈
      LinearMap.ker (LinearMap.range (standardDifference (R := R))).mkQ :=
    LinearMap.mem_ker.mpr hq
  rw [Submodule.ker_mkQ] at hr
  exact constantFirstBasisVector_not_range (R := R) m hm hr

theorem differenceCokernelBasis_limOne_chart (m : M) :
    (LinearEndomorphismTower.differenceCokernelIsoLimOne
      (vectorShift (R := R) (M := M))).hom.hom
        (differenceCokernelBasis (R := R) m) = limOneBasis (R := R) m := by
  change (cokernel.π (LinearEndomorphismTower.differenceMorphism
      (vectorShift (R := R) (M := M))) ≫
    (LinearEndomorphismTower.differenceCokernelIsoLimOne
      (vectorShift (R := R) (M := M))).hom).hom (constantFirstBasisVector m) = _
  rw [LinearEndomorphismTower.differenceCokernelIsoLimOne_projection]
  rfl

theorem differenceCokernelBasis_rightDerived_chart (m : M) :
    (LinearEndomorphismTower.differenceCokernelIsoRightDerived
      (vectorShift (R := R) (M := M))).hom.hom
        (differenceCokernelBasis (R := R) m) = rightDerivedBasis (R := R) m := by
  change (cokernel.π (LinearEndomorphismTower.differenceMorphism
      (vectorShift (R := R) (M := M))) ≫
    (LinearEndomorphismTower.differenceCokernelIsoRightDerived
      (vectorShift (R := R) (M := M))).hom).hom (constantFirstBasisVector m) = _
  rw [LinearEndomorphismTower.differenceCokernelIsoRightDerived_projection]
  rfl

theorem limOneBasis_ne_zero (m : M) (hm : m ≠ 0) : limOneBasis (R := R) m ≠ 0 := by
  intro h
  apply differenceCokernelBasis_ne_zero m hm
  have hh := congrArg
    (LinearEndomorphismTower.differenceCokernelIsoLimOne
      (vectorShift (R := R) (M := M))).inv.hom h
  simpa only [← differenceCokernelBasis_limOne_chart, ModuleCat.inv_hom_apply,
    map_zero] using hh

theorem rightDerivedBasis_ne_zero (m : M) (hm : m ≠ 0) :
    rightDerivedBasis (R := R) m ≠ 0 := by
  intro h
  apply differenceCokernelBasis_ne_zero m hm
  have hh := congrArg
    (LinearEndomorphismTower.differenceCokernelIsoRightDerived
      (vectorShift (R := R) (M := M))).inv.hom h
  simpa only [← differenceCokernelBasis_rightDerived_chart, ModuleCat.inv_hom_apply,
    map_zero] using hh

theorem rightDerivedBasis_injective :
    Function.Injective (rightDerivedBasis (R := R) (M := M)) := by
  intro m n h
  by_contra hmn
  have hz : rightDerivedBasis (R := R) (m - n) = 0 := by
    rw [map_sub, h, sub_self]
  exact rightDerivedBasis_ne_zero (m - n) (sub_ne_zero.mpr hmn) hz

theorem shiftLimit_isZero : IsZero (limit (shiftTower (R := R) (M := M))) := by
  apply IsZero.of_mono_eq_zero (sequentialLimitToProduct (shiftTower (R := R) (M := M)))
  apply Pi.hom_ext
  intro n
  rw [sequentialLimitToProduct_π, zero_comp]
  ext z
  have hz := backwardChain_zero (R := R)
    (fun n => (limit.π (shiftTower (R := R) (M := M)) (op n)).hom z) (by
      intro n
      have hh := congrArg (fun f => f.hom z)
        (limit.w (shiftTower (R := R) (M := M)) (homOfLE (Nat.le_succ n)).op)
      simpa only [LinearEndomorphismTower.tower_transition, ModuleCat.comp_apply,
        ModuleCat.ofHom_apply] using hh)
  exact hz n

def coefficientTowerMap (e : M →ₗ[R] N) :
    shiftTower (R := R) (M := M) ⟶ shiftTower (R := R) (M := N) :=
  LinearEndomorphismTower.towerMap (coefficientMap e) vectorShift vectorShift
    (coefficientMap_vectorShift e)

theorem coefficientTowerMap_basisProduct (e : M →ₗ[R] N) (m : M) :
    (sequentialProductMap (coefficientTowerMap e)).hom (basisProduct (R := R) m) =
      basisProduct (R := R) (e m) := by
  change ((LinearEndomorphismTower.productIso (vectorShift (R := R) (M := M))).hom ≫
    sequentialProductMap (coefficientTowerMap e)).hom (constantFirstBasisVector m) = _
  rw [← LinearEndomorphismTower.tupleMap_productIso]
  have ht : LinearMap.SequentialTriangular.tailMap (coefficientMap e)
      (constantFirstBasisVector m) = constantFirstBasisVector (e m) := by
    funext n
    exact coefficientMap_firstBasisVector e m
  simp only [ModuleCat.comp_apply, ModuleCat.ofHom_apply, ht]
  rfl

theorem rightDerivedBasis_coefficientMap (e : M →ₗ[R] N) :
    (((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).map
      (coefficientTowerMap e)).hom.comp (rightDerivedBasis (R := R) (M := M)) =
        (rightDerivedBasis (R := R) (M := N)).comp e := by
  ext m
  change (sequentialRightDerivedOneπ (shiftTower (R := R) (M := M)) ≫
    ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).map
      (coefficientTowerMap e)).hom (basisProduct (R := R) m) = _
  rw [← sequentialRightDerivedOneπ_naturality, ModuleCat.comp_apply,
    coefficientTowerMap_basisProduct]
  rfl

theorem coefficientMap_basis_ne_zero (e : M →ₗ[R] N) (m : M) (hm : e m ≠ 0) :
    (((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).map
      (coefficientTowerMap e)).hom (rightDerivedBasis (R := R) m) ≠ 0 := by
  have h := congrArg (fun f : M →ₗ[R]
    ((lim (J := ℕᵒᵖ) (C := ModuleCat.{u} R)).rightDerived 1).obj
      (shiftTower (R := R) (M := N)) => f m) (rightDerivedBasis_coefficientMap e)
  change _ = rightDerivedBasis (R := R) (e m) at h
  rw [h]
  exact rightDerivedBasis_ne_zero (e m) hm

end CategoryTheory.Limits.FinsuppShift
