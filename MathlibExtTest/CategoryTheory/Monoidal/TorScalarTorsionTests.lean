/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.NativeTorLinearity
import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Nonzero first Tor and scalar coefficient maps over the integers

The two-term resolution of the principal right quotient by 2 computes first Tor with the
nonflat coefficient ℤ/6ℤ. The ring lives in universe zero and both coefficients in universe
one. A genuine class detected by 3 modulo 6 is nonzero. Multiplication by 2 in the first
coefficient kills that class; multiplication by 3 preserves it.

The class, detector and coefficient maps use the native Tor bifunctor, the existing regular
projective resolution and homology cycle maps. No Tor outcome is supplied as an assumption.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped ModuleCat.UniverseTensor ZeroObject

namespace MathlibExtTest.NativeTorScalarTorsion

private abbrev S := ℤᵐᵒᵖ
private abbrev C := ModuleCat.{1} S
private abbrev X : C :=
  letI : Module S (ULift.{1} (ZMod 6)ᵐᵒᵖ) :=
    Module.compHom _ (Int.castRingHom (ZMod 6)).op
  ModuleCat.of S (ULift.{1} (ZMod 6)ᵐᵒᵖ)

local instance : Module S X := X.isModule
private abbrev U : C := ModuleCat.RegularElement.rightRegular.{0, 1} ℤ
private abbrev Y : C := ModuleCat.RegularElement.quotient.{0, 1} ℤ 2

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def P : ProjectiveResolution Y :=
  ModuleCat.RegularElement.projectiveResolution.{0, 1} ℤ 2 twoRegular

private abbrev F : C ⥤ C := (tensoringLeft C).obj X
private abbrev K : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev T : C := ((Tor C 1).obj X).obj Y
private def oneU : U := ULift.up (1 : S)
private def three : X := ULift.up (op (3 : ZMod 6))
private def unitIso : K.X 1 ≅ X := ρ_ X
private def tau : K.X 1 := unitIso.inv.hom three

private lemma twoThree : (op (2 : ℤ) : S) • three = 0 := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  decide

private lemma threeThree : (op (3 : ℤ) : S) • three = three := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  decide

private lemma three_ne_zero : three ≠ 0 := by
  intro h
  have hz := congrArg (fun x : X => x.down.unop) h
  exact (by decide : (3 : ZMod 6) ≠ 0) hz

private lemma resolving_d : P.complex.d 1 0 = (op (2 : ℤ) : S) • (𝟙 U) := by
  change ModuleCat.RegularElement.leftMultiplication.{0, 1} ℤ 2 =
    (op (2 : ℤ) : S) • (𝟙 U)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change x.down * op (2 : ℤ) = op (2 : ℤ) * x.down
  exact mul_comm _ _

private lemma tensor_d : K.d 1 0 = (op (2 : ℤ) : S) • (𝟙 (K.X 1)) := by
  have hd := congrArg (fun f : U ⟶ U => F.map f) resolving_d
  have hs := CategoryTheory.Functor.map_smul F (op (2 : ℤ)) (𝟙 U)
  have hi := CategoryTheory.Functor.map_id F U
  exact hd.trans (hs.trans (congrArg (fun f : F.obj U ⟶ F.obj U =>
    (op (2 : ℤ) : S) • f) hi))

private lemma tau_cycle : (K.d 1 0).hom tau = 0 := by
  let u : X →ₗ[S] K.X 1 := unitIso.inv.hom
  have h : (K.d 1 0).hom tau = (op (2 : ℤ) : S) • u three :=
    congrArg (fun f : K.X 1 ⟶ K.X 0 => f.hom tau) tensor_d
  exact h.trans ((u.map_smul (op (2 : ℤ)) three).symm.trans
    ((congrArg u twoThree).trans u.map_zero))

private def representative : U ⟶ K.X 1 :=
  ModuleCat.RegularElement.regularHomFrom ℤ (K.X 1) tau

private lemma representative_one : representative.hom oneU = tau := by
  change (1 : S) • tau = tau
  exact one_smul S tau

private lemma representative_closed : representative ≫ K.d 1 0 = 0 := by
  apply (ModuleCat.RegularElement.regularHomEquiv ℤ (K.X 0)).injective
  change (K.d 1 0).hom (representative.hom oneU) = 0
  exact (congrArg (K.d 1 0).hom representative_one).trans tau_cycle

private def cycleLift : U ⟶ K.cycles 1 :=
  K.liftCycles representative 0 (ChainComplex.next_nat_succ 0) representative_closed

private lemma higher_d_zero : K.d 2 1 = 0 := by
  have h : IsZero (K.X 2) :=
    F.map_isZero (ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 1}
      ℤ 2 twoRegular 2 (by decide))
  exact h.eq_of_src _ _

private def cyclesIso : K.cycles 1 ≅ K.homology 1 :=
  K.isoHomologyπ 2 1 (ChainComplex.prev ℕ 1) higher_d_zero

private def comparison : T ≅ K.homology 1 := P.isoLeftDerivedObj F 1
private def classMap : U ⟶ T := cycleLift ≫ cyclesIso.hom ≫ comparison.inv
private def detector : T ⟶ X :=
  comparison.hom ≫ cyclesIso.inv ≫ K.iCycles 1 ≫ unitIso.hom
private def xi : T := classMap.hom oneU

private lemma classMap_detector : classMap ≫ detector = representative ≫ unitIso.hom := by
  dsimp only [classMap, detector]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  simpa only [cycleLift, Category.assoc] using
    congrArg (fun f : U ⟶ K.X 1 => f ≫ unitIso.hom)
      (K.liftCycles_i representative 0 (ChainComplex.next_nat_succ 0) representative_closed)

private lemma detector_xi : detector.hom xi = three := by
  have h := congrArg (fun f : U ⟶ X => f.hom oneU) classMap_detector
  have hu := congrArg (fun f : X ⟶ X => f.hom three) unitIso.inv_hom_id
  exact h.trans ((congrArg unitIso.hom.hom representative_one).trans hu)

private instance detector_mono : Mono detector := by
  dsimp only [detector]
  infer_instance

private lemma detector_injective : Function.Injective detector.hom :=
  (ModuleCat.mono_iff_injective detector).mp inferInstance

private lemma xi_ne_zero : xi ≠ 0 := by
  intro h
  have hx : detector.hom xi = 0 := (congrArg detector.hom h).trans detector.hom.map_zero
  exact three_ne_zero (detector_xi.symm.trans hx)

private def coefficient (r : S) : X ⟶ X := r • (𝟙 X)
private def torCoefficient (r : S) : T ⟶ T :=
  ModuleCat.UniverseTensor.nativeTorFirstMapLinear S Y 1 (coefficient r)

private lemma torCoefficient_eq_smul (r : S) : torCoefficient r = r • (𝟙 T) := by
  change ((Tor C 1).map (r • (𝟙 X))).app Y = r • (𝟙 T)
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id,
    NatTrans.app_smul, NatTrans.id_app]

private lemma detector_coefficient (r : S) :
    detector.hom ((torCoefficient r).hom xi) = r • three := by
  have hm : (torCoefficient r).hom xi = r • xi :=
    congrArg (fun f : T ⟶ T => f.hom xi) (torCoefficient_eq_smul r)
  exact (congrArg detector.hom hm).trans
    ((detector.hom.map_smul r xi).trans (congrArg (fun x : X => r • x) detector_xi))

example : xi ≠ 0 := xi_ne_zero
example : detector.hom xi = ULift.up (op (3 : ZMod 6)) := detector_xi

example : (torCoefficient (op (2 : ℤ))).hom xi = 0 := by
  apply detector_injective
  exact (detector_coefficient (op (2 : ℤ))).trans
    (twoThree.trans detector.hom.map_zero.symm)

example : (torCoefficient (op (3 : ℤ))).hom xi = xi := by
  apply detector_injective
  exact (detector_coefficient (op (3 : ℤ))).trans (threeThree.trans detector_xi.symm)

example : (coefficient (op (2 : ℤ))).hom (ULift.up (op (1 : ZMod 6))) ≠ 0 := by
  intro h
  have hz := congrArg (fun x : X => x.down.unop) h
  exact (by decide : (2 : ZMod 6) ≠ 0) hz

example : (coefficient (op (3 : ℤ))).hom (ULift.up (op (1 : ZMod 6))) ≠ 0 := by
  intro h
  have hz := congrArg (fun x : X => x.down.unop) h
  exact (by decide : (3 : ZMod 6) ≠ 0) hz

example : ¬Module.Flat S X := by
  intro hflat
  let := hflat
  have hr : IsRegular (op (6 : ℤ) : S) := IsRegular.of_ne_zero (by
    intro h
    have hz := congrArg MulOpposite.unop h
    exact (by decide : (6 : ℤ) ≠ 0) hz)
  have hzero : (op (6 : ℤ) : S) • (ULift.up (op (1 : ZMod 6)) : X) = 0 := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    decide
  have hz := (Module.Flat.isSMulRegular_of_isRegular (M := X) hr)
    (hzero.trans (smul_zero (op (6 : ℤ))).symm)
  have hv := congrArg (fun x : X => x.down.unop) hz
  exact (by decide : (1 : ZMod 6) ≠ 0) hv

example : (Tor C 1).Additive := inferInstance
example : (Tor C 1).Linear S := inferInstance
example : ((Tor C 1).obj X).Additive := inferInstance
example : ((Tor C 1).obj X).Linear S := inferInstance
example : (F.leftDerived 1).Linear S := inferInstance
example : (projectiveResolutions C).Linear S := inferInstance

end MathlibExtTest.NativeTorScalarTorsion
