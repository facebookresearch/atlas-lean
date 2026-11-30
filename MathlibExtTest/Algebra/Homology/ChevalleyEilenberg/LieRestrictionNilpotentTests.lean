/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.LieNaturality
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Restriction to a nonzero nilpotent operator representation

The abelian rational Lie algebra acts on ℚ² through r ↦ r E01.
The actual coefficient restriction map sends ι(1)⊗e1 to ι(E01)⊗e1.
Its two boundary-naturality routes both give minus the empty exterior
word tensored with e0. Scalar doubling tests the coefficient natural
transformation, and conjugation by coordinate swap tests composition
with a second nonidentity Lie homomorphism.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace LieRestrictionNilpotentTests

private abbrev V := Fin 2 → ℚ
private abbrev A := Module.End ℚ V
private def e0 : V := ![1, 0]
private def e1 : V := ![0, 1]

private def E01 : A where
  toFun v := ![v 1, 0]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' r v := by funext i; fin_cases i <;> simp

private def E10 : A where
  toFun v := ![0, v 0]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' r v := by funext i; fin_cases i <;> simp

private lemma E01_e1 : E01 e1 = e0 := by
  funext i
  fin_cases i <;> rfl

private lemma E01_e0 : E01 e0 = 0 := by
  funext i
  fin_cases i <;> rfl

private lemma nilpotent : E01 * E01 = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> rfl

private def f : ℚ →ₗ⁅ℚ⁆ A where
  toLinearMap :=
    { toFun r := r • E01
      map_add' r s := add_smul r s E01
      map_smul' r s := by
        change (r * s) • E01 = r • s • E01
        exact mul_smul r s E01 }
  map_lie' {r s} := by
    change (r * s - s * r) • E01 = ⁅r • E01, s • E01⁆
    have hl : (r * s - s * r) • E01 = 0 := by
      rw [mul_comm r s, sub_self, zero_smul]
    have hr : ⁅r • E01, s • E01⁆ = (0 : A) := by
      calc
        _ = r • ⁅E01, s • E01⁆ := LieModule.smul_lie r E01 (s • E01)
        _ = r • s • ⁅E01, E01⁆ :=
          congrArg (fun a : A => r • a) (LieAlgebra.lie_smul s E01 E01)
        _ = 0 := by rw [LieRing.lie_self, smul_zero, smul_zero]
    exact hl.trans hr.symm

private lemma f_one : f 1 = E01 := one_smul ℚ E01

private abbrev N : LieModuleCat ℚ A := LieModuleCat.of ℚ A V
private abbrev M : LieModuleCat ℚ ℚ := LieModuleCat.restrictObj f N
private abbrev source := coefficientComplex ℚ ℚ M
private abbrev target := coefficientComplex ℚ A N
private abbrev restriction : source ⟶ target := coefficientRestrictionMap ℚ ℚ f N

private def input : source.X 1 :=
  exteriorPower.ιMulti ℚ 1 (fun _ => (1 : ℚ)) ⊗ₜ[ℚ] e1
private def mappedWord : target.X 1 :=
  exteriorPower.ιMulti ℚ 1 (fun _ => E01) ⊗ₜ[ℚ] e1
private def boundaryWord : target.X 0 :=
  -(exteriorPower.ιMulti ℚ 0 Fin.elim0 ⊗ₜ[ℚ] e0)

private lemma restriction_input : (restriction.f 1).hom input = mappedWord := by
  rw [input, coefficientRestrictionMap_f_tmul, exteriorPower.map_apply_ιMulti]
  simp only [Function.comp_def, LieHom.coe_toLinearMap, f_one]
  rfl

private lemma target_boundary : (target.d 1 0).hom mappedWord = boundaryWord := by
  rw [coefficientComplex_d_succ]
  change coefficientDifferential ℚ A N 0
    (exteriorPower.ιMulti ℚ 1 (fun _ => E01) ⊗ₜ[ℚ] e1) = _
  rw [coefficientDifferential_ι_tmul, Module.End.lie_apply, E01_e1]
  rfl

private lemma boundary_square :
    (restriction.f 0).hom ((source.d 1 0).hom input) =
      (target.d 1 0).hom ((restriction.f 1).hom input) := by
  have h := congrArg (fun t : source.X 1 ⟶ target.X 0 => t.hom input)
    (restriction.comm 1 0)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h.symm

private def operatorCoordinate : A →ₗ[ℚ] ℚ where
  toFun a := a e1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def vectorCoordinate : N →ₗ[ℚ] ℚ where
  toFun v := v 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def detector : target.X 1 →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map
      (operatorCoordinate.comp (exteriorPower.oneEquiv ℚ A).toLinearMap) vectorCoordinate)

private lemma detector_word : detector mappedWord = 1 := by
  change (TensorProduct.lid ℚ ℚ)
    (TensorProduct.map
      (operatorCoordinate.comp (exteriorPower.oneEquiv ℚ A).toLinearMap) vectorCoordinate
        (exteriorPower.ιMulti ℚ 1 (fun _ => E01) ⊗ₜ[ℚ] e1)) = 1
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  change (exteriorPower.oneEquiv ℚ A
    (exteriorPower.ιMulti ℚ 1 (fun _ => E01))) e1 0 * e1 1 = 1
  rw [exteriorPower.oneEquiv_ιMulti]
  rw [E01_e1]
  norm_num [e0, e1]

private def decodeZero : target.X 0 →ₗ[ℚ] N :=
  (TensorProduct.lid ℚ N).toLinearMap.comp
    (TensorProduct.map (exteriorPower.zeroEquiv ℚ A).toLinearMap LinearMap.id)

private lemma decodeZero_tmul (a : ⋀[ℚ]^0 A) (m : N) :
    decodeZero (a ⊗ₜ[ℚ] m) = (exteriorPower.zeroEquiv ℚ A a) • m := by
  change (TensorProduct.lid ℚ N)
    (TensorProduct.map (exteriorPower.zeroEquiv ℚ A).toLinearMap LinearMap.id
      (a ⊗ₜ[ℚ] m)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

private lemma boundary_coordinate : decodeZero boundaryWord 0 = -1 := by
  have ht : decodeZero (exteriorPower.ιMulti ℚ 0 Fin.elim0 ⊗ₜ[ℚ] (e0 : N)) =
      (e0 : N) := by
    exact (decodeZero_tmul (exteriorPower.ιMulti ℚ 0 Fin.elim0) (e0 : N)).trans
      (by rw [exteriorPower.zeroEquiv_ιMulti, one_smul])
  have hn : decodeZero boundaryWord = -(e0 : N) :=
    (decodeZero.map_neg (exteriorPower.ιMulti ℚ 0 Fin.elim0 ⊗ₜ[ℚ] (e0 : N))).trans
      (congrArg Neg.neg ht)
  exact congrArg (fun v : N => v 0) hn

example : E01 * E01 = 0 := nilpotent

example : (⁅E01, (e1 : N)⁆ : N) = e0 := by
  rw [Module.End.lie_apply, E01_e1]

example : E01 e1 ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : V => v 0) h
  rw [E01_e1] at h0
  norm_num [e0] at h0

example : (restriction.f 1).hom input = mappedWord := restriction_input

example : (restriction.f 1).hom input ≠ 0 := by
  intro h
  have hd := congrArg detector h
  rw [restriction_input, detector_word, map_zero] at hd
  exact (by norm_num : (1 : ℚ) ≠ 0) hd

example : (target.d 1 0).hom ((restriction.f 1).hom input) = boundaryWord := by
  rw [restriction_input]
  exact target_boundary

example : (restriction.f 0).hom ((source.d 1 0).hom input) = boundaryWord := by
  rw [boundary_square, restriction_input]
  exact target_boundary

example : decodeZero ((restriction.f 0).hom ((source.d 1 0).hom input)) 0 = -1 ∧
    decodeZero ((target.d 1 0).hom ((restriction.f 1).hom input)) 0 = -1 := by
  rw [boundary_square, restriction_input, target_boundary]
  exact ⟨boundary_coordinate, boundary_coordinate⟩

example :
    ((coefficientLieComplexMap ℚ ℚ f M N (LieModuleHom.id : M →ₗ⁅ℚ,ℚ⁆ M)).f 1).hom input =
      mappedWord :=
  restriction_input

private def twice : N ⟶ N := (2 : ℚ) • (LieModuleHom.id : N →ₗ⁅ℚ,A⁆ N)
private abbrev α := coefficientRestrictionNatTrans ℚ ℚ f

private lemma naturality_value :
    detector
      ((((coefficientComplexFunctor ℚ A).map twice).f 1).hom
        (((α.app N).f 1).hom input)) = 2 := by
  change detector (((coefficientComplexMap ℚ A N twice).f 1).hom
    ((restriction.f 1).hom input)) = 2
  have hr := congrArg
    (fun a : target.X 1 => detector (((coefficientComplexMap ℚ A N twice).f 1).hom a))
      restriction_input
  have hm : ((coefficientComplexMap ℚ A N twice).f 1).hom mappedWord =
      (2 : ℚ) • mappedWord := by
    have hmap := coefficientComplexMap_f_tmul ℚ A N twice 1
      (exteriorPower.ιMulti ℚ 1 (fun _ => E01)) (e1 : N)
    exact hmap.trans (TensorProduct.tmul_smul (2 : ℚ)
      (exteriorPower.ιMulti ℚ 1 (fun _ => E01)) (e1 : N))
  have hv : detector ((2 : ℚ) • mappedWord) = 2 :=
    (detector.map_smul (2 : ℚ) mappedWord).trans
      ((congrArg (fun q : ℚ => (2 : ℚ) • q) detector_word).trans (by norm_num))
  exact hr.trans ((congrArg detector hm).trans hv)

example :
    detector
      ((((coefficientComplexFunctor ℚ A).map twice).f 1).hom
        (((α.app N).f 1).hom input)) = 2 :=
  naturality_value

example :
    detector
      (((α.app N).f 1).hom
        ((((LieModuleCat.restrict f ⋙ coefficientComplexFunctor ℚ ℚ).map twice).f 1).hom
          input)) = 2 := by
  have h := congrArg (fun t : source ⟶ target => detector ((t.f 1).hom input))
    (α.naturality twice)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.trans naturality_value

private lemma restriction_generator {B B' : Type}
    [LieRing B] [LieAlgebra ℚ B] [LieRing B'] [LieAlgebra ℚ B']
    (φ : B →ₗ⁅ℚ⁆ B') (P : LieModuleCat ℚ B') (x : B) (m : P) :
    ((coefficientRestrictionMap ℚ B φ P).f 1).hom
        (exteriorPower.ιMulti ℚ 1 (fun _ => x) ⊗ₜ[ℚ] m) =
      exteriorPower.ιMulti ℚ 1 (fun _ => φ x) ⊗ₜ[ℚ] m := by
  have ht := coefficientRestrictionMap_f_tmul ℚ B φ P 1
    (exteriorPower.ιMulti ℚ 1 (fun _ => x)) m
  have hx : exteriorPower.map 1 φ.toLinearMap
      (exteriorPower.ιMulti ℚ 1 (fun _ => x)) =
      exteriorPower.ιMulti ℚ 1 (fun _ => φ x) := by
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  exact ht.trans (congrArg
    (fun a : ⋀[ℚ]^1 B' => a ⊗ₜ[ℚ] m) hx)

private def swapVector : V ≃ₗ[ℚ] V where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' v w := by funext i; fin_cases i <;> rfl
  map_smul' r v := by funext i; fin_cases i <;> rfl

private def h : A →ₗ⁅ℚ⁆ A := swapVector.lieConj.toLieHom

private lemma h_E01 : h E01 = E10 := by
  apply LinearMap.ext
  intro v
  funext i
  change swapVector (E01 (swapVector.symm v)) i = E10 v i
  fin_cases i <;> rfl

example : h E01 ≠ E01 := by
  intro he
  have hv := congrArg (fun a : A => a e0 1) he
  rw [h_E01, E01_e0] at hv
  norm_num [E10, e0] at hv

example :
    coefficientRestrictionMap ℚ ℚ f (LieModuleCat.restrictObj h N) ≫
        coefficientRestrictionMap ℚ A h N =
      coefficientRestrictionMap ℚ ℚ (h.comp f) N :=
  coefficientRestrictionMap_comp ℚ ℚ f h N

example :
    ((coefficientRestrictionMap ℚ A h N).f 1).hom
      (((coefficientRestrictionMap ℚ ℚ f (LieModuleCat.restrictObj h N)).f 1).hom
        (exteriorPower.ιMulti ℚ 1 (fun _ => (1 : ℚ)) ⊗ₜ[ℚ] (e0 : N))) =
      exteriorPower.ιMulti ℚ 1 (fun _ => E10) ⊗ₜ[ℚ] (e0 : N) := by
  have hf := restriction_generator f (LieModuleCat.restrictObj h N) 1
    (e0 : LieModuleCat.restrictObj h N)
  have hx := congrArg
    (fun a : A => exteriorPower.ιMulti ℚ 1 (fun _ => a) ⊗ₜ[ℚ]
      (e0 : LieModuleCat.restrictObj h N)) f_one
  have first := hf.trans hx
  have hs := congrArg ((coefficientRestrictionMap ℚ A h N).f 1).hom first
  have hh := restriction_generator h N E01 (e0 : N)
  have hy := congrArg
    (fun a : A => exteriorPower.ιMulti ℚ 1 (fun _ => a) ⊗ₜ[ℚ] (e0 : N)) h_E01
  exact hs.trans (hh.trans hy)

end LieRestrictionNilpotentTests
