/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.LocalizationScalarSquare
import MathlibExt.Algebra.Category.ModuleCat.SurjectiveScalarBaseChange
import Mathlib.RingTheory.Localization.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Prod

/-!
# Localization and quotient scalar maps on torsion coefficients

The diagonal map from `ZMod 6` to its square gives a localization square at units.
The unit `5` acts nontrivially on a tensor, and multiplication by `(2, 3)` gives
nonidentity coefficient maps through both routes of the localization comparison.
The ring still has the nonzero zero divisors `2` and `3`.

The quotient square from `ℤ → ZMod 12` to `ZMod 6 → ZMod 6` uses actual reduction
modulo `6`. Its kernel condition follows from the commuting square. The comparison
sends `5 ⊗ 7` to `5`; the restriction map sends `7` to `1` and kills the nonzero
class `6`.
-/

open CategoryTheory
open scoped TensorProduct ChangeOfRings

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.LocalizationQuotientScalar

namespace Localization

private abbrev R := ZMod 6
private abbrev A := R × R
private def diagonal : R →+* A := (RingHom.id R).prod (RingHom.id R)
private abbrev γ : R →+* R := RingHom.id R
private abbrev δ : A →+* A := RingHom.id A
private abbrev T : Submonoid R := IsUnit.submonoid R
private abbrev M : ModuleCat.{0} A := ModuleCat.of A A
private abbrev MR : ModuleCat.{0} R := (ModuleCat.restrictScalars diagonal).obj M
private abbrev E : ModuleCat.{0} R := (ModuleCat.extendScalars γ).obj MR
private abbrev N : ModuleCat.{0} A := (ModuleCat.extendScalars δ).obj M
private abbrev NR : ModuleCat.{0} R := (ModuleCat.restrictScalars diagonal).obj N

private theorem square : diagonal.comp γ = δ.comp diagonal := by
  apply RingHom.ext
  intro r
  rfl

private theorem localizedR :
    letI : Algebra R R := γ.toAlgebra; IsLocalization T R :=
  IsLocalization.self (M := T) (le_refl _)

private theorem imageUnits : T.map diagonal ≤ IsUnit.submonoid A := by
  rintro a ⟨r, hr, rfl⟩
  exact hr.map diagonal

private theorem localizedA :
    letI : Algebra A A := δ.toAlgebra; IsLocalization (T.map diagonal) A :=
  IsLocalization.self (M := T.map diagonal) imageUnits

private def comparison : E ≅ NR :=
  ModuleCat.localizationScalarSquareIso R A R A diagonal γ δ diagonal T square
    localizedR localizedA M

private def naturalComparison :
    ModuleCat.restrictScalars diagonal ⋙ ModuleCat.extendScalars γ ≅
      ModuleCat.extendScalars δ ⋙ ModuleCat.restrictScalars diagonal :=
  ModuleCat.localizationScalarSquareNatIso R A R A diagonal γ δ diagonal T square
    localizedR localizedA

private def detector : N ≃ₗ[A] A :=
  (ModuleCat.extendedCarrierTensorEquiv A A δ M).trans (TensorProduct.lid A A)

private lemma detector_tmul (a : A) (m : M) : detector (a ⊗ₜ[A, δ] m) = a * m :=
  (congrArg (TensorProduct.lid A A)
    (ModuleCat.extendedCarrierTensorEquiv_tmul A A δ M a m)).trans
      (TensorProduct.lid_tmul m a)

private def input : E := (5 : R) ⊗ₜ[R, γ] ((2, 3) : A)

private lemma comparison_coordinate : detector (comparison.hom input) = ((4, 3) : A) := by
  have h := ModuleCat.localizationScalarSquareIso_hom_tmul R A R A
    diagonal γ δ diagonal T square localizedR localizedA M (5 : R) ((2, 3) : A)
  exact (congrArg detector h).trans
    ((detector_tmul (diagonal 5) ((2, 3) : A)).trans (by decide))

private lemma input_ne_zero : input ≠ 0 := by
  intro h
  have hzero : detector (comparison.hom input) = 0 :=
    (congrArg (fun x : E => detector (comparison.hom x)) h).trans
      ((congrArg detector comparison.hom.hom.map_zero).trans detector.map_zero)
  exact (by decide : ((4, 3) : A) ≠ 0) (comparison_coordinate.symm.trans hzero)

private def coefficientMap : M ⟶ M := ModuleCat.ofHom
  { toFun := fun m => m * ((2, 3) : A)
    map_add' x y := add_mul x y _
    map_smul' r m := mul_assoc r m _ }

private def leftRoute : E ⟶ E :=
  (ModuleCat.extendScalars γ).map ((ModuleCat.restrictScalars diagonal).map coefficientMap)

private def rightRoute : NR ⟶ NR :=
  (ModuleCat.restrictScalars diagonal).map ((ModuleCat.extendScalars δ).map coefficientMap)

private lemma route_square : leftRoute ≫ comparison.hom = comparison.hom ≫ rightRoute :=
  ModuleCat.localizationScalarSquareIso_hom_naturality R A R A
    diagonal γ δ diagonal T square localizedR localizedA coefficientMap

private lemma left_coordinate : detector (comparison.hom (leftRoute input)) = ((2, 3) : A) := by
  have hm : leftRoute input = (5 : R) ⊗ₜ[R, γ] coefficientMap ((2, 3) : A) :=
    ModuleCat.ExtendScalars.map_tmul γ
      ((ModuleCat.restrictScalars diagonal).map coefficientMap) (5 : R) ((2, 3) : A)
  have hp := ModuleCat.localizationScalarSquareIso_hom_tmul R A R A
    diagonal γ δ diagonal T square localizedR localizedA M (5 : R)
      (coefficientMap ((2, 3) : A))
  exact (congrArg (fun x : E => detector (comparison.hom x)) hm).trans
    ((congrArg detector hp).trans
      ((detector_tmul (diagonal 5) (coefficientMap ((2, 3) : A))).trans (by decide)))

private lemma right_coordinate : detector (rightRoute (comparison.hom input)) = ((2, 3) : A) :=
  (congrArg (fun f : E ⟶ NR => detector (f input)) route_square).symm.trans left_coordinate

example : (5 : R) ∈ T :=
  ⟨{ val := 5, inv := 5, val_inv := by decide, inv_val := by decide }, rfl⟩

example : (2 : R) ≠ 0 ∧ (3 : R) ≠ 0 ∧ (2 : R) * 3 = 0 := by decide

example : diagonal (2 : R) = ((2, 2) : A) := rfl

example : input ≠ 0 ∧ detector (comparison.hom input) = ((4, 3) : A) :=
  ⟨input_ne_zero, comparison_coordinate⟩

example : detector ((naturalComparison.hom.app M) input) = ((4, 3) : A) := by
  have hm : naturalComparison.app M = comparison := by
    unfold naturalComparison ModuleCat.localizationScalarSquareNatIso comparison
    exact NatIso.ofComponents.app _ _ M
  have h : naturalComparison.hom.app M = comparison.hom :=
    (Iso.app_hom naturalComparison M).symm.trans
      (congrArg (fun e : E ≅ NR => e.hom) hm)
  exact (congrArg (fun f : E ⟶ NR => detector (f input)) h).trans comparison_coordinate

example : coefficientMap ((2, 3) : A) = ((4, 3) : A) := by decide

example : coefficientMap ≠ 𝟙 M := by
  intro h
  have hx : coefficientMap ((2, 3) : A) = ((2, 3) : A) :=
    congrArg (fun f : M ⟶ M => f ((2, 3) : A)) h
  exact (by decide : ((4, 3) : A) ≠ ((2, 3) : A)) hx

example : detector (comparison.hom (leftRoute input)) = ((2, 3) : A) := left_coordinate

example : detector (rightRoute (comparison.hom input)) = ((2, 3) : A) := right_coordinate

example : detector (rightRoute (comparison.hom input)) ≠ detector (comparison.hom input) := by
  intro h
  exact (by decide : ((2, 3) : A) ≠ ((4, 3) : A))
    (right_coordinate.symm.trans (h.trans comparison_coordinate))

end Localization

namespace Quotient

private abbrev R := ℤ
private abbrev S := ZMod 6
private abbrev A := ZMod 12
private abbrev B := ZMod 6
private abbrev φ : R →+* A := Int.castRingHom A
private abbrev ψ : S →+* B := RingHom.id S
private abbrev γ : R →+* S := Int.castRingHom S
private def reduction : A →+* B := ZMod.castHom (by decide : 6 ∣ 12) B

private theorem φ_surjective : Function.Surjective φ := ZMod.intCast_surjective
private theorem ψ_surjective : Function.Surjective ψ := Function.surjective_id

private theorem square : reduction.comp φ = ψ.comp γ := RingHom.ext_int _ _

private theorem kernelCondition : (RingHom.ker φ).map γ = RingHom.ker ψ := by
  have h : (RingHom.ker φ).map γ = ⊥ :=
    (Ideal.map_eq_bot_iff_le_ker γ).mpr (by
      intro r hr
      change φ r = 0 at hr
      change γ r = 0
      have hc : reduction (φ r) = γ r := DFunLike.congr_fun square r
      exact hc.symm.trans ((congrArg reduction hr).trans reduction.map_zero))
  exact h.trans ((RingHom.injective_iff_ker_eq_bot ψ).mp Function.injective_id).symm

private def comparison :
    (ModuleCat.extendScalars γ).obj
        ((ModuleCat.restrictScalars φ).obj (ModuleCat.of A A)) ≅
      (ModuleCat.restrictScalars ψ).obj (ModuleCat.of B B) :=
  ModuleCat.surjectiveScalarBaseChangeIso R S A B φ ψ γ
    φ_surjective ψ_surjective kernelCondition

private def restrictionMap :=
  ModuleCat.surjectiveScalarRestrictionMap R S A B φ ψ γ
    φ_surjective ψ_surjective kernelCondition

private lemma reduction_seven : reduction (7 : A) = (1 : B) :=
  (map_natCast reduction 7).trans (by decide)

private lemma reduction_six : reduction (6 : A) = 0 :=
  (map_natCast reduction 6).trans (by decide)

private def input : (ModuleCat.extendScalars γ).obj
    ((ModuleCat.restrictScalars φ).obj (ModuleCat.of A A)) :=
  (5 : S) ⊗ₜ[R, γ] (7 : A)

private lemma comparison_coordinate : comparison.hom input = (5 : B) :=
  (ModuleCat.surjectiveScalarBaseChangeIso_hom_tmul R S A B φ ψ γ
    φ_surjective ψ_surjective kernelCondition reduction square (5 : S) (7 : A)).trans
      ((congrArg (fun b : B => ψ 5 * b) reduction_seven).trans (by decide))

private lemma input_ne_zero : input ≠ 0 := by
  intro h
  have hz : comparison.hom input = 0 :=
    (congrArg (fun x => comparison.hom x) h).trans comparison.hom.hom.map_zero
  exact (by decide : (5 : B) ≠ 0) (comparison_coordinate.symm.trans hz)

private lemma restriction_seven : restrictionMap (7 : A) = (1 : B) :=
  (ModuleCat.surjectiveScalarRestrictionMap_apply R S A B φ ψ γ
    φ_surjective ψ_surjective kernelCondition reduction square (7 : A)).trans reduction_seven

private lemma restriction_six : restrictionMap (6 : A) = 0 :=
  (ModuleCat.surjectiveScalarRestrictionMap_apply R S A B φ ψ γ
    φ_surjective ψ_surjective kernelCondition reduction square (6 : A)).trans reduction_six

example : Function.Surjective reduction := ZMod.castHom_surjective (by decide : 6 ∣ 12)

example : (6 : A) ≠ 0 ∧ restrictionMap (6 : A) = 0 := ⟨by decide, restriction_six⟩

example : (7 : A) ≠ 0 ∧ restrictionMap (7 : A) = (1 : B) := ⟨by decide, restriction_seven⟩

example : input ≠ 0 ∧ comparison.hom input = (5 : B) :=
  ⟨input_ne_zero, comparison_coordinate⟩

example : restrictionMap (7 : A) = ψ (γ 7) := by
  have h : ψ (γ (7 : R)) = (1 : B) := by
    change (7 : ZMod 6) = 1
    decide
  exact restriction_seven.trans h.symm

example : restrictionMap (6 : A) = ψ (γ 6) := by
  have h : ψ (γ (6 : R)) = (0 : B) := by
    change (6 : ZMod 6) = 0
    decide
  exact restriction_six.trans h.symm

example : comparison.hom ((5 : S) ⊗ₜ[R, γ] (6 : A)) = 0 :=
  (ModuleCat.surjectiveScalarBaseChangeIso_hom_tmul R S A B φ ψ γ
    φ_surjective ψ_surjective kernelCondition reduction square (5 : S) (6 : A)).trans
      ((congrArg (fun b : B => ψ 5 * b) reduction_six).trans (mul_zero _))

end Quotient

end MathlibExtTest.LocalizationQuotientScalar
