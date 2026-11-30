/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.TensorQuotientLieMap
public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Tensor quotient coefficients through a nonidentity Lie map

The map x -> 2x intertwines the doubled source actions with the ordinary actions on lifted
target factors. The four coefficient carriers lie in universes 0, 1, 2 and 3. Actual modulo-three
multiplication detects a surviving tensor of units and its nonzero Lie-generator value.
The target detector is lifted into universe 4, retaining the scalar-restriction and bilinear
descent equations without a flatness or output-comparison assumption.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieTensorQuotientLieMap

private abbrev M := ZMod 6
private abbrev N := ULift.{1} M
private abbrev A := ULift.{2} M
private abbrev B := ULift.{3} M
private abbrev P := ZMod 3
private abbrev V := ULift.{4} P
private abbrev U := UniversalEnvelopingAlgebra ℤ ℤ

private def twice : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    change (2 : ℤ) • (0 : ℤ) = 0
    exact smul_zero (2 : ℤ)

private instance : LieRingModule ℤ M :=
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom M twice
private instance : LieModule ℤ ℤ M := by
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ M := LieModule.ofAssociativeModule
  exact LieModule.compLieHom M twice
private instance (priority := 2000) : LieRingModule ℤ N :=
  letI : LieRingModule ℤ N := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom N twice
private instance (priority := 2000) : LieModule ℤ ℤ N := by
  letI : LieRingModule ℤ N := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ N := LieModule.ofAssociativeModule
  exact LieModule.compLieHom N twice
private instance (priority := 2000) : LieRingModule ℤ A := LieRingModule.ofAssociativeModule
private instance (priority := 2000) : LieModule ℤ ℤ A := LieModule.ofAssociativeModule
private instance (priority := 2000) : LieRingModule ℤ B := LieRingModule.ofAssociativeModule
private instance (priority := 2000) : LieModule ℤ ℤ B := LieModule.ofAssociativeModule
private instance : LieRingModule ℤ P :=
  letI : LieRingModule ℤ P := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom P twice
private instance : LieModule ℤ ℤ P := by
  letI : LieRingModule ℤ P := LieRingModule.ofAssociativeModule
  letI : LieModule ℤ ℤ P := LieModule.ofAssociativeModule
  exact LieModule.compLieHom P twice

private abbrev cast3 := ZMod.castHom (by decide : 3 ∣ 6) P
private def cM : M →ₗ[ℤ] P where
  toFun := cast3
  map_add' := cast3.map_add
  map_smul' z m := map_zsmul cast3.toAddMonoidHom m z
private def cN : N →ₗ[ℤ] P := cM.comp (ULift.moduleEquiv : N ≃ₗ[ℤ] M).toLinearMap
private def cA : A →ₗ[ℤ] P := cM.comp (ULift.moduleEquiv : A ≃ₗ[ℤ] M).toLinearMap
private def cB : B →ₗ[ℤ] P := cM.comp (ULift.moduleEquiv : B ≃ₗ[ℤ] M).toLinearMap

private def g : M →ₗ[ℤ] A := (ULift.moduleEquiv : A ≃ₗ[ℤ] M).symm.toLinearMap
private def h : N →ₗ[ℤ] B :=
  (ULift.moduleEquiv : B ≃ₗ[ℤ] M).symm.toLinearMap.comp
    (ULift.moduleEquiv : N ≃ₗ[ℤ] M).toLinearMap
private theorem hg (x : ℤ) (m : M) : g ⁅x, m⁆ = ⁅twice x, g m⁆ := rfl
private theorem hh (x : ℤ) (n : N) : h ⁅x, n⁆ = ⁅twice x, h n⁆ := rfl

private def S : LieSubmodule ℤ ℤ M :=
  { cM.ker with
    lie_mem := by
      intro x m hm
      change cM ((twice x) • m) = 0
      have H : cM m = 0 := hm
      rw [cM.map_smul, H, smul_zero] }
private def T : LieSubmodule ℤ ℤ N :=
  { cN.ker with
    lie_mem := by
      intro x n hn
      change cN ((twice x) • n) = 0
      have H : cN n = 0 := hn
      rw [cN.map_smul, H, smul_zero] }
private def S' : LieSubmodule ℤ ℤ A :=
  { cA.ker with
    lie_mem := by
      intro x a ha
      change cA (x • a) = 0
      have H : cA a = 0 := ha
      rw [cA.map_smul, H, smul_zero] }
private def T' : LieSubmodule ℤ ℤ B :=
  { cB.ker with
    lie_mem := by
      intro x b hb
      change cB (x • b) = 0
      have H : cB b = 0 := hb
      rw [cB.map_smul, H, smul_zero] }
private theorem hS : S.toSubmodule ≤ S'.toSubmodule.comap g := by
  intro m hm
  exact hm
private theorem hT : T.toSubmodule ≤ T'.toSubmodule.comap h := by
  intro n hn
  exact hn

private def mulCast (a : A) : B →ₗ[ℤ] P where
  toFun b := cA a * cB b
  map_add' b₁ b₂ := by rw [cB.map_add, mul_add]
  map_smul' z b := by
    rw [cB.map_smul]
    simp only [zsmul_eq_mul]
    ring
private def pairing : A →ₗ⁅ℤ,ℤ⁆ B →ₗ[ℤ] P where
  toLinearMap :=
    { toFun := mulCast
      map_add' := by
        intro a₁ a₂
        apply LinearMap.ext
        intro b
        change cA (a₁ + a₂) * cB b = cA a₁ * cB b + cA a₂ * cB b
        rw [cA.map_add, add_mul]
      map_smul' := by
        intro z a
        apply LinearMap.ext
        intro b
        change cA (z • a) * cB b = z • (cA a * cB b)
        rw [cA.map_smul]
        simp only [zsmul_eq_mul]
        ring }
  map_lie' := by
    intro x a
    apply LinearMap.ext
    intro b
    change cA (x • a) * cB b = ((2 : ℤ) • x) • (cA a * cB b) - cA a * cB (x • b)
    rw [cA.map_smul, cB.map_smul]
    simp only [zsmul_eq_mul, Int.cast_mul]
    ring

private def pairingV : A →ₗ⁅ℤ,ℤ⁆ B →ₗ[ℤ] V :=
  (TensorProduct.LieModule.liftLie ℤ ℤ A B V).symm
    ((ULift.upLieModuleHom ℤ P ℤ).comp (TensorProduct.LieModule.liftLie ℤ ℤ A B P pairing))

private theorem pairingV_apply (a : A) (b : B) : pairingV a b = ULift.up (cA a * cB b) := by
  have H := LieModuleHom.congr_fun
    ((TensorProduct.LieModule.liftLie ℤ ℤ A B V).apply_symm_apply
      ((ULift.upLieModuleHom ℤ P ℤ).comp (TensorProduct.LieModule.liftLie ℤ ℤ A B P pairing)))
        (a ⊗ₜ[ℤ] b)
  rw [TensorProduct.LieModule.liftLie_apply] at H
  exact H

private theorem hbS : ∀ a ∈ S', ∀ b, pairingV a b = 0 := by
  intro a ha b
  rw [pairingV_apply]
  have H : cA a = 0 := ha
  rw [H, zero_mul]
  rfl
private theorem hbT : ∀ a, ∀ b ∈ T', pairingV a b = 0 := by
  intro a b hb
  rw [pairingV_apply]
  have H : cB b = 0 := hb
  rw [H, mul_zero]
  rfl

private abbrev QS := (M ⧸ S) ⊗[ℤ] (N ⧸ T)
private abbrev QT := (A ⧸ S') ⊗[ℤ] (B ⧸ T')
private def desc : QT →ₗ⁅ℤ,ℤ⁆ V :=
  TensorProduct.LieModule.bilinearQuotientDesc S' T' pairingV hbS hbT
private theorem desc_tmul (a : A) (b : B) :
    desc (LieSubmodule.Quotient.mk' S' a ⊗ₜ[ℤ] LieSubmodule.Quotient.mk' T' b) =
      ULift.up (cA a * cB b) :=
  (TensorProduct.LieModule.bilinearQuotientDesc_tmul_mk S' T' pairingV hbS hbT a b).trans
    (pairingV_apply a b)
private def rawMap : QS →ₗ[ℤ] QT :=
  TensorProduct.map (Submodule.mapQ S.toSubmodule S'.toSubmodule g hS)
    (Submodule.mapQ T.toSubmodule T'.toSubmodule h hT)
private abbrev W := TensorProduct.LieModule.quotientRelations S T
private abbrev W' := TensorProduct.LieModule.quotientRelations S' T'
private def rawRelationMap : ((M ⊗[ℤ] N) ⧸ W) →ₗ[ℤ] (A ⊗[ℤ] B) ⧸ W' :=
  Submodule.mapQ W.toSubmodule W'.toSubmodule (TensorProduct.map g h)
    (TensorProduct.LieModule.quotientRelations_le_comap_linear g h S T S' T' hS hT)
private def unitSource : QS := LieSubmodule.Quotient.mk' S (1 : M) ⊗ₜ[ℤ]
  LieSubmodule.Quotient.mk' T (ULift.up (1 : M))

private theorem unit_detected : desc (rawMap unitSource) = ULift.up (1 : P) := by
  change desc (LieSubmodule.Quotient.mk' S' (ULift.up (1 : M)) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T' (ULift.up (1 : M))) = _
  rw [desc_tmul]
  change ULift.up (cast3 (1 : M) * cast3 (1 : M)) = ULift.up (1 : P)
  simp only [map_one, one_mul]

private def pulled := LieHom.bilinearLieMapPullback twice g h hg hh pairingV
private def pulledAction : LieRingModule ℤ V := LieRingModule.compLieHom V twice
private theorem pulledModule : @LieModule ℤ ℤ V _ _ _ _ _ pulledAction :=
  LieModule.compLieHom V twice
private theorem pulledVanishes :
    (∀ m ∈ S, ∀ n, pulled m n = 0) ∧ (∀ m, ∀ n ∈ T, pulled m n = 0) :=
  LieHom.bilinearLieMapPullback_vanishes twice g h hg hh pairingV S T S' T' hS hT hbS hbT
private def sourceDesc :
    letI := pulledAction
    letI := pulledModule
    QS →ₗ⁅ℤ,ℤ⁆ V := by
  letI := pulledAction
  letI := pulledModule
  exact TensorProduct.LieModule.bilinearQuotientDesc S T pulled
    pulledVanishes.1 pulledVanishes.2

private theorem sourceDesc_detected : sourceDesc unitSource = ULift.up (1 : P) := by
  have H := LieHom.bilinearLieMapPullback_desc twice g h hg hh pairingV
    S T S' T' hS hT hbS hbT unitSource
  change sourceDesc unitSource = desc (rawMap unitSource) at H
  exact H.trans unit_detected

private theorem three_mem : (3 : M) ∈ S := by
  change cast3 (3 : M) = 0
  have H : cast3 (3 : M) = (3 : P) := cast3.map_natCast 3
  exact H.trans (by decide : (3 : P) = 0)

example : desc (rawMap unitSource) = ULift.up (1 : P) := unit_detected

example : sourceDesc unitSource = ULift.up (1 : P) := sourceDesc_detected

example : sourceDesc unitSource ≠ 0 := by
  rw [sourceDesc_detected]
  intro H
  have H0 := congrArg ULift.down H
  exact (by decide : (1 : P) ≠ 0) H0

example : rawRelationMap.comp
    (TensorProduct.LieModule.quotientTensorEquiv S T).toLinearEquiv.toLinearMap =
    (TensorProduct.LieModule.quotientTensorEquiv S' T').toLinearEquiv.toLinearMap.comp rawMap :=
  TensorProduct.LieModule.quotientTensorEquiv_linear_naturality g h S T S' T' hS hT

example : (TensorProduct.LieModule.quotientTensorEquiv S' T').symm.toLinearEquiv.toLinearMap.comp
    rawRelationMap = rawMap.comp
      (TensorProduct.LieModule.quotientTensorEquiv S T).symm.toLinearEquiv.toLinearMap :=
  TensorProduct.LieModule.quotientTensorEquiv_symm_linear_naturality g h S T S' T' hS hT

example :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (M ⧸ S))
      (LieModule.universalEnvelopingAction ℤ ℤ (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (A ⧸ S'))
      (LieModule.universalEnvelopingAction ℤ ℤ (B ⧸ T'))
    letI := LieModule.universalEnvelopingModule ℤ ℤ ((M ⊗[ℤ] N) ⧸ W)
    letI := LieModule.universalEnvelopingModule ℤ ℤ ((A ⊗[ℤ] B) ⧸ W')
    ∀ t : QS,
      LieHom.restrictedTensorRelationMap twice g h hg hh S T S' T' hS hT
          (TensorProduct.LieModule.envelopingQuotientTensorEquiv S T t) =
        TensorProduct.LieModule.envelopingQuotientTensorEquiv S' T'
          (LieHom.restrictedTensorQuotientMap twice g h hg hh S T S' T' hS hT t) :=
  LieHom.restrictedTensorQuotientEquiv_naturality twice g h hg hh S T S' T' hS hT

example :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (M ⧸ S))
      (LieModule.universalEnvelopingAction ℤ ℤ (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (A ⧸ S'))
      (LieModule.universalEnvelopingAction ℤ ℤ (B ⧸ T'))
    letI := LieModule.universalEnvelopingModule ℤ ℤ ((M ⊗[ℤ] N) ⧸ W)
    letI := LieModule.universalEnvelopingModule ℤ ℤ ((A ⊗[ℤ] B) ⧸ W')
    ∀ x : (M ⊗[ℤ] N) ⧸ W,
      (TensorProduct.LieModule.envelopingQuotientTensorEquiv S' T').symm
          (LieHom.restrictedTensorRelationMap twice g h hg hh S T S' T' hS hT x) =
        LieHom.restrictedTensorQuotientMap twice g h hg hh S T S' T' hS hT
          ((TensorProduct.LieModule.envelopingQuotientTensorEquiv S T).symm x) :=
  LieHom.restrictedTensorQuotientEquiv_symm_naturality twice g h hg hh S T S' T' hS hT

example : unitSource ≠ 0 := by
  intro H
  have hd := congrArg (fun q : QS => desc (rawMap q)) H
  rw [unit_detected, map_zero, map_zero] at hd
  have H0 := congrArg ULift.down hd
  exact (by decide : (1 : P) ≠ 0) H0

example : (LieSubmodule.Quotient.mk' S (3 : M) ⊗ₜ[ℤ]
    LieSubmodule.Quotient.mk' T (ULift.up (1 : M)) : QS) = 0 := by
  rw [(LieSubmodule.Quotient.mk_eq_zero S).mpr three_mem, TensorProduct.zero_tmul]

example :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (M ⧸ S))
      (LieModule.universalEnvelopingAction ℤ ℤ (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction ℤ ℤ (A ⧸ S'))
      (LieModule.universalEnvelopingAction ℤ ℤ (B ⧸ T'))
    letI : Module U QT := Module.compHom QT (UniversalEnvelopingAlgebra.map ℤ twice).toRingHom
    desc (LieHom.restrictedTensorQuotientMap twice g h hg hh S T S' T' hS hT unitSource) =
      ULift.up (1 : P) := unit_detected

example : UniversalEnvelopingAlgebra.map ℤ twice (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) =
    UniversalEnvelopingAlgebra.ι ℤ (2 : ℤ) := by
  rw [UniversalEnvelopingAlgebra.map_ι]
  rfl

example : desc (rawMap (LieModule.universalEnvelopingAction ℤ ℤ QS
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) unitSource)) = ULift.up (1 : P) := by
  have H := LieHom.tensorQuotientMap_coproduct_intertwines twice g h hg hh S T S' T' hS hT
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) unitSource
  rw [LieModule.tensorAction_eq ℤ ℤ, LieModule.tensorAction_eq ℤ ℤ] at H
  change rawMap (LieModule.universalEnvelopingAction ℤ ℤ QS
    (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ)) unitSource) = _ at H
  rw [H, LieModuleHom.universalEnvelopingAction_map desc,
    UniversalEnvelopingAlgebra.map_ι, unit_detected, LieModule.universalEnvelopingAction_ι]
  change ULift.up ((4 : ℤ) • (1 : P)) = ULift.up (1 : P)
  decide

end MathlibExtTest.LieTensorQuotientLieMap
