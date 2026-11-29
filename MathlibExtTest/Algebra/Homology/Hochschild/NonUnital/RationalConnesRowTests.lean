/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.Hochschild.NonUnital.ConnesComparison
import MathlibExt.Algebra.Homology.Hochschild.NonUnital.SBI
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A nonzero rational matrix class in the Connes row quotient

The antisymmetric coordinate a₀₁b₁₀−a₁₀b₀₁ kills 1−t₁ because t₁ is minus swap.
It detects the actual augmentation of E₀₁⊗E₁₀ with value 1. The even and odd
contraction operators have values −1/2 and 1/2, and the SBI projection kills
the same nonzero word in a retained column. No homology or invertibility outcome is assumed.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct BigOperators

namespace RationalConnesRowTests

private abbrev A := Matrix (Fin 2) (Fin 2) ℚ
private abbrev V := A ⊗[ℚ] TensorPower ℚ 1 A
private abbrev x : A := Matrix.single 0 1 1
private abbrev y : A := Matrix.single 1 0 1
private abbrev word (a b : A) : V := a ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => b)
private abbrev e : TensorPower ℚ 1 A ≃ₗ[ℚ] A :=
  PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0
private abbrev T : Module.End ℚ V := TensorPower.consCyclicOperator ℚ A 1
private abbrev f : Module.End ℚ V := (((cyclicBicomplex ℚ A).d 1 0).f 1).hom
private def pair : A →ₗ[ℚ] TensorPower ℚ 1 A →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun a b => a 0 1 * e b 1 0 - a 1 0 * e b 0 1)
    (fun a b c => by simp only [Matrix.add_apply]; ring)
    (fun r a b => by simp only [Matrix.smul_apply, smul_eq_mul]; ring)
    (fun a b c => by simp only [map_add, Matrix.add_apply]; ring)
    (fun r a b => by simp only [map_smul, Matrix.smul_apply, smul_eq_mul]; ring)
private def anti : V →ₗ[ℚ] ℚ := TensorProduct.lift pair

private lemma anti_word (a b : A) : anti (word a b) = a 0 1 * b 1 0 - a 1 0 * b 0 1 := by
  rw [anti, TensorProduct.lift.tmul]
  change a 0 1 * e (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => b)) 1 0 -
    a 1 0 * e (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => b)) 0 1 = _
  simp only [e, PiTensorProduct.subsingletonEquiv_apply_tprod]

private lemma rotate_word (a b : A) : T (word a b) = -(word b a) := by
  let v : Fin 2 → A := Fin.cons a (fun _ : Fin 1 => b)
  have hs : (fun i : Fin 1 => v i.castSucc) = (fun _ : Fin 1 => a) := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    rfl
  have ht := TensorPower.consCyclicOperator_tmul ℚ A 1 v
  simp only [pow_one] at ht
  change T (word a b) = (-1 : ℚ) •
    (b ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i : Fin 1 => v i.castSucc)) at ht
  rw [hs] at ht
  have ht' : T (word a b) = (-1 : ℚ) • word b a := ht
  exact ht'.trans (neg_one_smul ℚ (word b a))

private lemma anti_cyclic : anti.comp T = anti := by
  apply TensorProduct.ext'
  intro a b
  have hb : b = PiTensorProduct.tprod ℚ (fun _ : Fin 1 => e b) := by
    apply e.injective
    exact (PiTensorProduct.subsingletonEquiv_apply_tprod 0 (fun _ : Fin 1 => e b)).symm
  rw [hb]
  change anti (T (word a (e b))) = anti (word a (e b))
  rw [rotate_word, map_neg, anti_word, anti_word]
  ring

private lemma anti_relation : anti.comp f = 0 := by
  change anti.comp (((cyclicBicomplex ℚ A).d 1 0).f 1).hom = 0
  rw [connesComplex_levelMap ℚ A 1, LinearMap.comp_sub, LinearMap.comp_id, anti_cyclic]
  exact sub_self anti

private def detector : V ⧸ LinearMap.range f →ₗ[ℚ] ℚ :=
  (LinearMap.range f).liftQ anti (by
    rintro z ⟨v, rfl⟩
    change anti (f v) = 0
    exact congrArg (fun g : V →ₗ[ℚ] ℚ => g v) anti_relation)
private abbrev E := connesComplexXIsoRangeQuotient ℚ A 1
private abbrev augmented : (connesComplex ℚ A).X 1 :=
  ((cyclicRowAugmentation ℚ A 1).f 0).hom (word x y)

private lemma augmentation_coordinate :
    E.hom.hom augmented = (LinearMap.range f).mkQ (word x y) := by
  have hπ : (cyclicRowAugmentation ℚ A 1).f 0 ≫ E.hom =
      ModuleCat.ofHom (LinearMap.range f).mkQ := by
    rw [cyclicRowAugmentation_f_zero]
    exact connesComplex_X_isoRangeQuotient_π ℚ A 1
  exact (ModuleCat.comp_apply _ _ (word x y)).symm.trans
    (congrArg (fun g : NonUnital.chainLevel ℚ A A 1 ⟶ ModuleCat.of ℚ (V ⧸ LinearMap.range f) =>
      g.hom (word x y)) hπ)

private lemma detected : detector (E.hom.hom augmented) = (1 : ℚ) := by
  rw [augmentation_coordinate]
  change anti (word x y) = 1
  rw [anti_word]
  norm_num [x, y, Matrix.single_apply]

local instance : Invertible (((1 + 1 : ℕ) : ℚ)) :=
  invertibleOfNonzero (by norm_num)
private lemma even_operator : (cyclicRowContractionOperator ℚ A 1 0).hom = -((1 / 2 : ℚ) • T) := by
  have hw : (∑ i ∈ Finset.range 2, i • T ^ i) = T := by
    simp [Finset.sum_range_succ]
  change (if Even 0 then -(⅟(2 : ℚ) • (∑ i ∈ Finset.range 2, i • T ^ i))
    else ⅟(2 : ℚ) • 1) = _
  rw [if_pos (show Even 0 from ⟨0, rfl⟩), hw, invOf_eq_inv]
  norm_num
private lemma odd_operator :
    (cyclicRowContractionOperator ℚ A 1 1).hom = (1 / 2 : ℚ) • (1 : Module.End ℚ V) := by
  change (if Even 1 then -(⅟(2 : ℚ) • (∑ i ∈ Finset.range 2, i • T ^ i))
    else ⅟(2 : ℚ) • 1) = _
  rw [if_neg (by decide : ¬ Even 1), invOf_eq_inv]
  norm_num

example : detector (E.hom.hom augmented) = (1 : ℚ) := detected
example : augmented ≠ 0 := by
  intro h
  have hz : detector (E.hom.hom augmented) = 0 :=
    (congrArg (fun z => detector (E.hom.hom z)) h).trans
      ((congrArg detector E.hom.hom.map_zero).trans detector.map_zero)
  exact (by norm_num : (1 : ℚ) ≠ 0) (detected.symm.trans hz)
example : anti ((cyclicRowContractionOperator ℚ A 1 0).hom (word x y)) = -(1 / 2 : ℚ) := by
  rw [even_operator]
  change anti (-((1 / 2 : ℚ) • T (word x y))) = _
  rw [map_neg, map_smul, congrArg (fun g : V →ₗ[ℚ] ℚ => g (word x y)) anti_cyclic, anti_word]
  norm_num [x, y, Matrix.single_apply, smul_eq_mul]
example : anti ((cyclicRowContractionOperator ℚ A 1 1).hom (word x y)) = (1 / 2 : ℚ) := by
  rw [odd_operator]
  change anti ((1 / 2 : ℚ) • word x y) = _
  rw [map_smul, anti_word]
  norm_num [x, y, Matrix.single_apply, smul_eq_mul]
example : ((cyclicRowAugmentation ℚ A 1).f 1).hom (word x y) = 0 := by
  rw [cyclicRowAugmentation_f_succ ℚ A 1 0]
  rfl
example : ((cyclicTwoColumnSequence ℚ A).g.f 2).hom
    (((cyclicBicomplex ℚ A).ιTotal (ComplexShape.down ℕ) 1 1 2 (by decide)).hom (word x y)) =
      0 := by
  have h := cyclicTwoColumnProjection_retained ℚ A (1 : Fin 2) 1 2 (by decide)
  have hx := congrArg (fun g : NonUnital.chainLevel ℚ A A 1 ⟶
      (cyclicTwoColumnSequence ℚ A).X₃.X 2 =>
    g.hom (word x y)) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using hx

end RationalConnesRowTests
