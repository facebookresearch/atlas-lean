/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationIdealRange
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationIdealRangeTest

private abbrev S : Subalgebra ℤ (Bool → ℤ) := ⊤
private abbrev I : Ideal ℤ := Ideal.span ({2} : Set ℤ)
private abbrev J : Submodule ℤ ℤ := I.restrictScalars ℤ
private abbrev Q := ℤ ⧸ I

private theorem two_mem : (2 : ℤ) ∈ I := Ideal.mem_span_singleton_self 2

private theorem three_not_mem : (3 : ℤ) ∉ I := by
  rw [Ideal.mem_span_singleton]
  decide

-- The quotient has no ring section: it has characteristic two, unlike the source.
example : IsEmpty (Q →+* ℤ) := by
  constructor
  intro s
  have ht : (2 : Q) = 0 := by
    change Ideal.Quotient.mk I 2 = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr two_mem
  have h : s ((2 : ℕ) : Q) = s ((0 : ℕ) : Q) := congrArg s ht
  rw [map_natCast, map_natCast] at h
  omega

private theorem quotientEval_injective : Function.Injective (S.tensorEvalPi Q) := by
  let e : S ≃ₗ[ℤ] (Bool → ℤ) := Subalgebra.topEquiv.toLinearEquiv
  let p := (TensorProduct.comm ℤ S Q).trans
    ((e.lTensor Q).trans (TensorProduct.piScalarRight ℤ ℤ Q Bool))
  have hp (z : S ⊗[ℤ] Q) : p z = S.tensorEvalPi Q z := by
    induction z using TensorProduct.inductionOn with
    | tmul f a =>
      simp only [p, LinearEquiv.trans_apply, TensorProduct.comm_tmul, LinearEquiv.lTensor_tmul,
        TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
      funext x
      rw [Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul]
      rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  intro a b hab
  exact p.injective ((hp a).trans (hab.trans (hp b).symm))

private def leftFn : S := ⟨fun x ↦ if x then 0 else 3, trivial⟩
private def rightFn : S := ⟨fun x ↦ if x then 5 else 0, trivial⟩
private def two : J := ⟨2, two_mem⟩

private def evenTensor : S ⊗[ℤ] ℤ := leftFn ⊗ₜ 2 + rightFn ⊗ₜ 2
private def idealTensor : S ⊗[ℤ] J := leftFn ⊗ₜ two + rightFn ⊗ₜ two

private def idealEval : S ⊗[ℤ] J →ₗ[ℤ] Bool → J :=
  (TensorProduct.piScalarRightHom ℤ ℤ J Bool).comp
    ((S.val.toLinearMap.lTensor J).comp (TensorProduct.comm ℤ S J).toLinearMap)

private theorem idealEval_tmul (f : S) (a : J) (x : Bool) :
    idealEval (f ⊗ₜ[ℤ] a) x = f.val x • a := by
  change TensorProduct.piScalarRightHom ℤ ℤ J Bool
    (S.val.toLinearMap.lTensor J (TensorProduct.comm ℤ S J (f ⊗ₜ[ℤ] a))) x = _
  rw [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.piScalarRightHom_tmul]
  rfl

private theorem evenValues (x : Bool) : S.tensorEvalPi ℤ evenTensor x = if x then 10 else 6 := by
  rw [Subalgebra.tensorEvalPi_apply, evenTensor, map_add,
    Subalgebra.tensorEval_tmul, Subalgebra.tensorEval_tmul]
  cases x <;> decide

-- Both points are read on the ideal tensor without transporting an algebra evaluation equation.
example : ((idealEval idealTensor false : J) : ℤ) = 6 ∧
    ((idealEval idealTensor true : J) : ℤ) = 10 := by
  have h (x : Bool) : idealEval idealTensor x = leftFn.val x • two + rightFn.val x • two := by
    rw [idealTensor, map_add, Pi.add_apply, idealEval_tmul, idealEval_tmul]
  constructor <;> rw [h] <;> decide

example : S.tensorEvalPi ℤ evenTensor false = 6 ∧ S.tensorEvalPi ℤ evenTensor true = 10 :=
  ⟨evenValues false, evenValues true⟩

example : evenTensor ≠ 0 := by
  intro h
  have hz := evenValues false
  rw [h, map_zero, Pi.zero_apply] at hz
  omega

example : J.subtype.lTensor S idealTensor = evenTensor := by
  rw [idealTensor, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  rfl

example : ∃ t : S ⊗[ℤ] J, J.subtype.lTensor S t = evenTensor := by
  apply S.exists_idealTensor_of_tensorEvalPi_mem I quotientEval_injective
  intro x
  rw [evenValues]
  cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rw [Ideal.mem_span_singleton] <;> decide

private def oddTensor : S ⊗[ℤ] ℤ := leftFn ⊗ₜ 1 + rightFn ⊗ₜ 2

private theorem oddValue : S.tensorEvalPi ℤ oddTensor false = 3 := by
  rw [Subalgebra.tensorEvalPi_apply, oddTensor, map_add,
    Subalgebra.tensorEval_tmul, Subalgebra.tensorEval_tmul]
  decide

-- The second function is in the algebra evaluation range but its residue is nonzero at `false`.
example : Ideal.Quotient.mk I (S.tensorEvalPi ℤ oddTensor false) ≠ 0 := by
  rw [oddValue]
  exact fun h ↦ three_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h)

example : ¬ ∃ t : S ⊗[ℤ] J, ∀ x, (idealEval t x : ℤ) = S.tensorEvalPi ℤ oddTensor x := by
  rintro ⟨t, ht⟩
  exact three_not_mem ((ht false |>.trans oddValue) ▸ (idealEval t false).property)

end FunctionEvaluationIdealRangeTest
