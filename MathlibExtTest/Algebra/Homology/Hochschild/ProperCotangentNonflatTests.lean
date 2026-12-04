/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.Hochschild.ProperShuffleCotangentAQTarget
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proper quotient and cotangent maps with nonflat polynomial coefficients

The ground ring is ℚ, B=ℚ[X], and M=ℚ has the B-action X↦1. The regular element
X−1 annihilates the nonzero coefficient1, so M is not flat over B. For P=B[T] with
augmentation T↦1, the actual map T↦T² preserves augmentation.

The proper degree-one class of 1⊗T maps to 1⊗dT. Differentiating in T and then
evaluating T and X at1 constructs a derivation detector. It evaluates that class to1,
and the two actual native/cotangent naturality routes to2. All scalar actions use the
existing augmented coefficient dictionaries; no flatness or comparison outcome is assumed.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory
open ModuleCat.Algebra.Hochschild.Symmetric
open ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra
open scoped TensorProduct

namespace ProperCotangentNonflatTests

private abbrev k := ℚ
private abbrev R := Polynomial k
private abbrev P := Polynomial R
private abbrev B : CommAlgCat.{0} k := CommAlgCat.of k R
private abbrev evalB : R →ₐ[k] ℚ := Polynomial.aeval (1 : k)
private abbrev evalT : P →ₐ[R] R := Polynomial.aeval (1 : R)
private abbrev evaluate : P →ₐ[k] ℚ := evalB.comp (evalT.restrictScalars k)
private abbrev phiB : P →ₐ[R] P := Polynomial.aeval ((Polynomial.X : P) ^ 2)
private abbrev phi : P →ₐ[k] P := phiB.restrictScalars k
private abbrev ε : P →ₐ[k] R := evalT.restrictScalars k
private abbrev U : Over B := Over.mk (CommAlgCat.ofHom ε)

private lemma augmented_square : evalT.comp phiB = evalT := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, phiB, Polynomial.aeval_X, map_pow, one_pow]
private def f : U ⟶ U := Over.homMk (CommAlgCat.ofHom phi) (by
  apply CommAlgCat.hom_ext
  change (evalT.comp phiB).restrictScalars k = evalT.restrictScalars k
  exact congrArg (fun g : P →ₐ[R] R => g.restrictScalars k) augmented_square)
private abbrev T : P := (Polynomial.X : P)
private lemma f_T : f.left.hom T = T ^ 2 := by
  change phiB (Polynomial.X : P) = (Polynomial.X : P) ^ 2
  exact Polynomial.aeval_X _

local instance : Module R ℚ := Module.compHom ℚ evalB.toRingHom
local instance : IsScalarTower k R ℚ where
  smul_assoc r b m := by
    change evalB (r • b) * m = r * (evalB b * m)
    rw [map_smul]
    exact mul_assoc r (evalB b) m
local instance : SMulCommClass k R ℚ where
  smul_comm r b m := mul_left_comm r (evalB b) m
local instance : Module P ℚ := coefficientModule k B ℚ U
local instance : IsScalarTower k P ℚ := coefficientTower k B ℚ U
local instance : SMulCommClass k P ℚ := coefficientCommutes k B ℚ U

attribute [local instance] coefficientModule coefficientCommutes coefficientTower

private abbrev regularElement : B := (Polynomial.X : R) - 1
private lemma regularElement_ne_zero : regularElement ≠ 0 := by
  intro h
  have hv := congrArg (Polynomial.aeval (0 : ℚ)) h
  simp only [regularElement, map_sub, Polynomial.aeval_X, map_one, map_zero] at hv
  norm_num at hv
private lemma annihilator : regularElement • (1 : ℚ) = 0 := by
  change evalB ((Polynomial.X : R) - 1) * 1 = 0
  simp only [map_sub, Polynomial.aeval_X, map_one, sub_self, zero_mul]
private lemma coefficient_not_flat : ¬ Module.Flat B ℚ := by
  intro h
  letI : Module.Flat B ℚ := h
  have hr : IsRegular regularElement := isRegular_iff_ne_zero.mpr regularElement_ne_zero
  have he : (1 : ℚ) = 0 := Module.Flat.isSMulRegular_of_isRegular (M := ℚ) hr
    (annihilator.trans (smul_zero regularElement).symm)
  exact one_ne_zero he

private def partialT : Derivation k U.left ℚ :=
  { toLinearMap := evaluate.toLinearMap.comp
      ((Polynomial.derivative : P →ₗ[R] P).restrictScalars k)
    map_one_eq_zero' := by
      change evaluate (Polynomial.derivative (1 : P)) = 0
      rw [Polynomial.derivative_one, map_zero]
    leibniz' p q := by
      change evaluate (Polynomial.derivative (p * q)) =
        evaluate p * evaluate (Polynomial.derivative q) +
          evaluate q * evaluate (Polynomial.derivative p)
      rw [Polynomial.derivative_mul, map_add, map_mul, map_mul]
      ring }
private abbrev differentialEval : KaehlerDifferential k U.left →ₗ[U.left] ℚ :=
  partialT.liftKaehlerDifferential
private lemma differentialEval_D (p : P) :
    differentialEval (KaehlerDifferential.D k U.left p) = evaluate (Polynomial.derivative p) :=
  Derivation.liftKaehlerDifferential_comp_D partialT p
private def paired : ℚ →ₗ[U.left] KaehlerDifferential k U.left →ₗ[U.left] ℚ :=
  LinearMap.mk₂ U.left (fun m w => m * differentialEval w)
    (fun m n w => add_mul m n (differentialEval w))
    (fun p m w => by
      change (evaluate p * m) * differentialEval w = evaluate p * (m * differentialEval w)
      exact mul_assoc (evaluate p) m (differentialEval w))
    (fun m w z => by rw [map_add, mul_add])
    (fun p m w => by
      rw [map_smul]
      change m * (evaluate p * differentialEval w) = evaluate p * (m * differentialEval w)
      exact mul_left_comm m (evaluate p) (differentialEval w))
private abbrev Target := cotangentModule k B ℚ U
private def detector (z : Target) : ℚ := (TensorProduct.lift paired) (ULift.down z)
private abbrev wordTarget (p : P) : Target :=
  ULift.up ((1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left p)
private lemma detector_zero : detector (0 : Target) = 0 := by
  change (TensorProduct.lift paired) 0 = 0
  exact map_zero _
private lemma detector_D (p : P) :
    detector (wordTarget p) = evaluate (Polynomial.derivative p) := by
  change (TensorProduct.lift paired)
    ((1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left p) = _
  rw [TensorProduct.lift.tmul]
  change (1 : ℚ) * differentialEval (KaehlerDifferential.D k U.left p) = _
  rw [one_mul, differentialEval_D]
private lemma detector_T : detector (wordTarget T) = 1 := by
  rw [detector_D, Polynomial.derivative_X, map_one]
private lemma detector_square : detector (wordTarget (T ^ 2)) = 2 := by
  rw [detector_D, Polynomial.derivative_X_sq]
  simp [evaluate, evalT, evalB]

private lemma square_word : wordTarget (T ^ 2) = (2 : k) • wordTarget T := by
  have hcoeff : (T : U.left) • (1 : ℚ) = 1 := by
    change evaluate T * 1 = 1
    simp [evaluate, evalT, evalB]
  have hbalance : (1 : ℚ) ⊗ₜ[U.left] (@SMul.smul U.left (KaehlerDifferential k U.left) _ T
        (KaehlerDifferential.D k U.left T)) =
      (1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left T :=
    (TensorProduct.smul_tmul (R := U.left) (R' := U.left)
      T (1 : ℚ) (KaehlerDifferential.D k U.left T)).symm.trans
      (congrArg (fun m : ℚ => m ⊗ₜ[U.left] KaehlerDifferential.D k U.left T) hcoeff)
  have hD : KaehlerDifferential.D k U.left (T ^ 2) =
      (@SMul.smul U.left (KaehlerDifferential k U.left) _ T
        (KaehlerDifferential.D k U.left T)) +
      (@SMul.smul U.left (KaehlerDifferential k U.left) _ T
        (KaehlerDifferential.D k U.left T)) := by
    rw [pow_two]
    exact (KaehlerDifferential.D k U.left).leibniz T T
  have hraw : (1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left (T ^ 2) =
      ((1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left T) +
        ((1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left T) := by
    rw [hD, TensorProduct.tmul_add]
    simp only [hbalance]
  have hup : wordTarget (T ^ 2) = wordTarget T + wordTarget T := by
    apply ULift.ext
    exact hraw
  exact hup.trans ((two_smul k (wordTarget T)).symm)

private abbrev properClass : (complex k B ℚ U).X 0 :=
  (rawPositiveRelations k P ℚ 1).mkQ
    ((1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => T))
private abbrev Native := (nativeGroundCoefficientFunctor k B ℚ).obj U
private abbrev e := nativeCoefficientLevelIso k B ℚ U
private abbrev α := nativeScalarAugmentation k B ℚ U
private abbrev nativeClass : Native := α.hom properClass
private abbrev initial : Target := e.hom.hom nativeClass
private lemma initial_word : initial = wordTarget T := by
  have hα := nativeScalarAugmentation_tprod k B ℚ U (1 : ℚ) (fun _ : Fin 1 => T)
  exact (congrArg e.hom.hom hα).trans (nativeCoefficientLevelIso_one_D k B ℚ U 1 T)
private lemma initial_value : detector initial = 1 :=
  (congrArg detector initial_word).trans detector_T

private abbrev nativeMap := (nativeGroundCoefficientFunctor k B ℚ).map f
private abbrev targetMap := cotangentMap k B ℚ f
private abbrev nativeRoute : Target := e.hom.hom (nativeMap.hom nativeClass)
private abbrev targetRoute : Target := targetMap.hom initial
private lemma native_route_word : nativeRoute = wordTarget (T ^ 2) := by
  have hα := nativeScalarAugmentation_tprod k B ℚ U (1 : ℚ) (fun _ : Fin 1 => T)
  have hN := nativeGroundCoefficientFunctor_map_D k B ℚ f (1 : ℚ) T
  have hE := nativeCoefficientLevelIso_one_D k B ℚ U (1 : ℚ) (f.left.hom T)
  exact (congrArg e.hom.hom ((congrArg nativeMap.hom hα).trans hN)).trans
    (hE.trans (congrArg wordTarget f_T))
private lemma target_route_word : targetRoute = wordTarget (T ^ 2) := by
  exact (congrArg targetMap.hom initial_word).trans
    ((cotangentMap_D k B ℚ f (1 : ℚ) T).trans (congrArg wordTarget f_T))
private lemma routes_equal : nativeRoute = targetRoute := by
  have h := nativeCoefficientLevelIso_naturality k B ℚ f
  have hx := congrArg (fun g : Native ⟶ Target => g.hom nativeClass) h
  have hL : (nativeMap ≫ e.hom).hom nativeClass = nativeRoute :=
    congrArg (fun g : Native →ₗ[k] Target => g nativeClass)
      (ModuleCat.hom_comp nativeMap e.hom)
  have hR : (e.hom ≫ targetMap).hom nativeClass = targetRoute :=
    congrArg (fun g : Native →ₗ[k] Target => g nativeClass)
      (ModuleCat.hom_comp e.hom targetMap)
  exact hL.symm.trans (hx.trans hR)

private abbrev s := scalarAugmentation k B ℚ U
private abbrev quotientMap :=
  ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra.map k B ℚ f
private abbrev properRoute : Target := e.hom.hom (α.hom ((quotientMap.f 0).hom properClass))
private lemma scalar_point (x : (complex k B ℚ U).X 0) :
    s.hom x = e.hom.hom (α.hom x) := by
  have h : s = α ≫ e.hom := by
    change s = (s ≫ e.inv) ≫ e.hom
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  exact (congrArg (fun g : (complex k B ℚ U).X 0 ⟶ Target => g.hom x) h).trans
    (congrArg (fun g : (complex k B ℚ U).X 0 →ₗ[k] Target => g x)
      (ModuleCat.hom_comp α e.hom))
private lemma proper_route_equal : properRoute = targetRoute := by
  have h := scalarAugmentation_naturality k B ℚ f
  have hx := congrArg (fun g : (complex k B ℚ U).X 0 ⟶ Target => g.hom properClass) h
  have hL : ((quotientMap.f 0) ≫ s).hom properClass = s.hom ((quotientMap.f 0).hom properClass) :=
    congrArg (fun g : (complex k B ℚ U).X 0 →ₗ[k] Target => g properClass)
      (ModuleCat.hom_comp (quotientMap.f 0) s)
  have hR : (s ≫ targetMap).hom properClass = targetMap.hom (s.hom properClass) :=
    congrArg (fun g : (complex k B ℚ U).X 0 →ₗ[k] Target => g properClass)
      (ModuleCat.hom_comp s targetMap)
  exact (scalar_point ((quotientMap.f 0).hom properClass)).symm.trans
    ((hL.symm.trans (hx.trans hR)).trans (congrArg targetMap.hom (scalar_point properClass)))

example : ¬ Module.Flat B ℚ := coefficient_not_flat
example : (Polynomial.X : R) ≠ 1 := by
  intro h
  exact regularElement_ne_zero (sub_eq_zero.mpr h)
example : initial = wordTarget T := initial_word
example : detector initial = (1 : ℚ) := initial_value
example : properClass ≠ 0 := by
  intro h
  have hz : detector initial = 0 := by
    change detector (e.hom.hom (α.hom properClass)) = 0
    rw [h, map_zero, map_zero]
    exact detector_zero
  exact one_ne_zero (initial_value.symm.trans hz)
example : e.inv.hom initial = nativeClass := by
  change e.inv.hom (e.hom.hom nativeClass) = nativeClass
  exact ModuleCat.inv_hom_apply e nativeClass
example : nativeRoute = targetRoute := routes_equal
example : detector nativeRoute = (2 : ℚ) :=
  (congrArg detector native_route_word).trans detector_square
example : detector targetRoute = (2 : ℚ) :=
  (congrArg detector target_route_word).trans detector_square
example : nativeRoute = (2 : k) • initial := by
  rw [native_route_word, square_word, initial_word]
example : targetRoute = (2 : k) • initial := by
  rw [target_route_word, square_word, initial_word]
example : targetRoute ≠ 0 := by
  intro h
  have hv := congrArg detector h
  have hvalue : detector targetRoute = 2 :=
    (congrArg detector target_route_word).trans detector_square
  rw [hvalue, detector_zero] at hv
  norm_num at hv
example : properRoute = targetRoute := proper_route_equal
example : detector properRoute = (2 : ℚ) :=
  (congrArg detector proper_route_equal).trans
    ((congrArg detector target_route_word).trans detector_square)

end ProperCotangentNonflatTests
