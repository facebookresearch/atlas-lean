/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnecting
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedFinsuppShift

/-!
# The connecting class of the finite-support extension tower

The terms are `W = 𝔽₂ × (ℕ →₀ 𝔽₂)` with the transition
`(a,v) ↦ (a,a e₀ + shift v)`. The kernel is the original shift tower
and the quotient is the constant scalar tower. The native connecting
map sends scalar one to the nonzero constant-e₀ class in the actual
first derived limit of the kernel. Its image in the W tower is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open LinearMap.SequentialFinsupp

namespace CategoryTheory.Limits.FinsuppShiftConnecting

abbrev F₂ := ZMod 2
abbrev V := FinsuppVector F₂
abbrev W := F₂ × V

local instance : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{0} F₂) :=
  CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev kernelTower : ℕᵒᵖ ⥤ ModuleCat.{0} F₂ :=
  FinsuppShift.shiftTower (R := F₂) (M := F₂)

abbrev extensionTower : ℕᵒᵖ ⥤ ModuleCat.{0} F₂ :=
  AugmentedFinsuppShift.extensionTower (1 : F₂)

def scalarTower : ℕᵒᵖ ⥤ ModuleCat.{0} F₂ :=
  Functor.const ℕᵒᵖ (ModuleCat.of F₂ F₂)

theorem extension_transition_apply (w : W) :
    LinearMap.SequentialTriangular.transition (vectorShift (R := F₂) (M := F₂))
      (AugmentedFinsuppShift.tau (1 : F₂)) w =
        (w.1, Finsupp.single 0 w.1 + vectorShift (R := F₂) w.2) := by
  apply Prod.ext
  · rfl
  · change AugmentedFinsuppShift.tau (1 : F₂) w.1 + vectorShift (R := F₂) w.2 = _
    rw [AugmentedFinsuppShift.f2_tau_eq_lsingle]
    rfl

abbrev inclusion : kernelTower ⟶ extensionTower :=
  AugmentedFinsuppShift.tailToExtension (1 : F₂)

def scalarProjection : extensionTower ⟶ scalarTower :=
  NatTrans.ofOpSequence (fun _ => ModuleCat.ofHom (LinearMap.fst F₂ F₂ V)) (by
    intro n
    rw [LinearEndomorphismTower.tower_transition]
    ext w
    rfl)

theorem inclusion_scalarProjection : inclusion ≫ scalarProjection = 0 := by
  ext n v
  rfl

def system : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{0} F₂) :=
  ShortComplex.mk inclusion scalarProjection inclusion_scalarProjection

def degreewiseSplitting (n : ℕ) :
    (system.map ((evaluation ℕᵒᵖ (ModuleCat.{0} F₂)).obj (op n))).Splitting where
  r := ModuleCat.ofHom (LinearMap.snd F₂ F₂ V)
  s := ModuleCat.ofHom ((LinearMap.id : F₂ →ₗ[F₂] F₂).prod (0 : F₂ →ₗ[F₂] V))
  f_r := by ext v; rfl
  s_g := by ext a; rfl
  id := by
    ext w
    apply Prod.ext
    · change (0 : F₂) + w.1 = w.1
      exact zero_add _
    · change w.2 + 0 = w.2
      exact add_zero _

theorem system_shortExact : system.ShortExact :=
  SequentialConnecting.shortExact_of_degreewise system
    (fun n => (degreewiseSplitting n).shortExact)

def scalarCone : Cone scalarTower where
  pt := ModuleCat.of F₂ F₂
  π :=
    { app := fun _ => 𝟙 _
      naturality := by intro n m f; simp [scalarTower] }

def scalarCone_isLimit : IsLimit scalarCone where
  lift s := s.π.app (op 0)
  fac s n := by
    have h := s.π.naturality (homOfLE (Nat.zero_le n.unop)).op
    simpa [scalarTower, scalarCone] using h
  uniq s m h := by
    simpa [scalarCone] using h (op 0)

def scalarLimitIso : limit scalarTower ≅ ModuleCat.of F₂ F₂ :=
  limit.isoLimitCone ⟨scalarCone, scalarCone_isLimit⟩

@[reassoc, simp]
theorem scalarLimitIso_inv_projection (n : ℕ) :
    scalarLimitIso.inv ≫ limit.π scalarTower (op n) = 𝟙 _ :=
  limit.isoLimitCone_inv_π ⟨scalarCone, scalarCone_isLimit⟩ (op n)

def scalarUnit : limit scalarTower := scalarLimitIso.inv.hom (1 : F₂)

@[simp]
theorem scalarUnit_projection (n : ℕ) :
    (limit.π scalarTower (op n)).hom scalarUnit = 1 := by
  change (scalarLimitIso.inv ≫ limit.π scalarTower (op n)).hom (1 : F₂) = 1
  rw [scalarLimitIso_inv_projection]
  rfl

abbrev liftElement : sequentialProduct extensionTower :=
  AugmentedFinsuppShift.scalarPreimage (1 : F₂)

abbrev kernelElement : sequentialProduct kernelTower :=
  FinsuppShift.basisProduct (R := F₂) (1 : F₂)

theorem liftElement_projection (n : ℕ) :
    (Pi.π (fun n : ℕ => extensionTower.obj (op n)) n).hom liftElement = (1, 0) := by
  rw [AugmentedFinsuppShift.f2_scalarPreimage_chart]
  change ((LinearEndomorphismTower.productIso (LinearMap.SequentialTriangular.transition
      (vectorShift (R := F₂) (M := F₂)) (AugmentedFinsuppShift.tau (1 : F₂)))).hom ≫
    Pi.π (fun n : ℕ => extensionTower.obj (op n)) n).hom
      (fun _ : ℕ => ((1 : F₂), 0)) = (1, 0)
  rw [LinearEndomorphismTower.productIso_projection]
  rfl

def scalarProductLift : ModuleCat.of F₂ F₂ ⟶ sequentialProduct extensionTower :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton F₂ (sequentialProduct extensionTower) liftElement)

def kernelProductLift : ModuleCat.of F₂ F₂ ⟶ sequentialProduct kernelTower :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton F₂ (sequentialProduct kernelTower) kernelElement)

theorem scalarProductLift_projection :
    scalarProductLift ≫ sequentialProductMap scalarProjection =
      scalarLimitIso.inv ≫ sequentialLimitToProduct scalarTower := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialProductMap_π, Category.assoc,
    sequentialLimitToProduct_π, scalarLimitIso_inv_projection]
  ext a
  change ((Pi.π (fun n : ℕ => extensionTower.obj (op n)) n).hom
    (a • liftElement)).1 = a
  rw [map_smul, liftElement_projection]
  change a * (1 : F₂) = a
  exact mul_one a

theorem kernelProductLift_inclusion :
    kernelProductLift ≫ sequentialProductMap inclusion =
      scalarProductLift ≫ sequentialDifference extensionTower := by
  ext a
  change (sequentialProductMap inclusion).hom (a • kernelElement) =
    (sequentialDifference extensionTower).hom (a • liftElement)
  rw [map_smul, map_smul, AugmentedFinsuppShift.tailToExtension_basis_is_difference]

/-- This equality comes from the native snake connecting map and the
actual product lifts. It identifies the entire scalar linear map. -/
theorem connecting_scalarLimitIso_inv :
    scalarLimitIso.inv ≫ SequentialConnecting.connecting system system_shortExact =
      ModuleCat.ofHom (FinsuppShift.rightDerivedBasis (R := F₂) (M := F₂)) := by
  calc
    scalarLimitIso.inv ≫ SequentialConnecting.connecting system system_shortExact =
        kernelProductLift ≫ sequentialRightDerivedOneπ kernelTower :=
      SequentialConnecting.connecting_eq_of_product_lifts system system_shortExact
        scalarLimitIso.inv scalarProductLift kernelProductLift
          scalarProductLift_projection kernelProductLift_inclusion
    _ = ModuleCat.ofHom (FinsuppShift.rightDerivedBasis (R := F₂) (M := F₂)) := by
      ext a
      change (sequentialRightDerivedOneπ kernelTower).hom (a • kernelElement) = _
      rw [map_smul]
      change a • FinsuppShift.rightDerivedBasis (R := F₂) (1 : F₂) =
        FinsuppShift.rightDerivedBasis (R := F₂) a
      rw [← map_smul]
      simp only [smul_eq_mul, mul_one]

theorem connecting_scalarUnit :
    (SequentialConnecting.connecting system system_shortExact).hom scalarUnit =
      FinsuppShift.rightDerivedBasis (R := F₂) (1 : F₂) := by
  change (scalarLimitIso.inv ≫ SequentialConnecting.connecting system system_shortExact).hom
    (1 : F₂) = _
  rw [connecting_scalarLimitIso_inv]
  rfl

theorem connecting_scalarUnit_ne_zero :
    (SequentialConnecting.connecting system system_shortExact).hom scalarUnit ≠ 0 := by
  rw [connecting_scalarUnit]
  exact FinsuppShift.rightDerivedBasis_ne_zero (R := F₂) _ (by decide)

theorem connecting_scalarUnit_extension_zero :
    (((lim (J := ℕᵒᵖ) (C := ModuleCat.{0} F₂)).rightDerived 1).map inclusion).hom
      ((SequentialConnecting.connecting system system_shortExact).hom scalarUnit) = 0 := by
  change (SequentialConnecting.connecting system system_shortExact ≫
    ((lim (J := ℕᵒᵖ) (C := ModuleCat.{0} F₂)).rightDerived 1).map inclusion).hom scalarUnit = 0
  rw [SequentialConnecting.connecting_rightDerivedMap_zero]
  rfl

def limOneConnecting : limit scalarTower ⟶ sequentialLimOne kernelTower :=
  SequentialConnecting.connecting system system_shortExact ≫
    (sequentialLimOneIsoRightDerived kernelTower).hom

theorem limOneConnecting_scalarUnit : limOneConnecting.hom scalarUnit =
    FinsuppShift.limOneBasis (R := F₂) (1 : F₂) := by
  rw [limOneConnecting, ModuleCat.comp_apply, connecting_scalarUnit]
  change (sequentialRightDerivedOneπ kernelTower ≫
    (sequentialLimOneIsoRightDerived kernelTower).hom).hom kernelElement = _
  simp only [sequentialRightDerivedOneπ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem limOneConnecting_scalarUnit_extension_zero :
    (sequentialLimOneMap inclusion).hom (limOneConnecting.hom scalarUnit) = 0 := by
  rw [limOneConnecting_scalarUnit]
  exact AugmentedFinsuppShift.limOneBasis_extension_zero (1 : F₂)

end CategoryTheory.Limits.FinsuppShiftConnecting
