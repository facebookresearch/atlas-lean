/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.ZMod.Basic
import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFiniteProducts

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationFiniteProductsTest

private def Coeff : Bool → Type
  | false => ℤ
  | true => ZMod 5

private instance (i : Bool) : Semiring (Coeff i) := by
  cases i <;> unfold Coeff <;> infer_instance

private instance (i : Bool) : Algebra ℤ (Coeff i) := by
  cases i <;> unfold Coeff <;> infer_instance

private abbrev S : Subalgebra ℤ (Bool → ℤ) := ⊥

private def pieces : (i : Bool) → S ⊗[ℤ] Coeff i
  | false => (algebraMap ℤ S 2) ⊗ₜ (3 : ℤ)
  | true => (algebraMap ℤ S 3) ⊗ₜ (3 : ZMod 5)

private def assembled : S ⊗[ℤ] (∀ i, Coeff i) :=
  (Algebra.TensorProduct.piRight ℤ ℤ S Coeff).symm pieces

private def desired : (i : Bool) → Coeff i
  | false => (6 : ℤ)
  | true => (4 : ZMod 5)

private theorem eval_piece (x i : Bool) :
    S.tensorEvalPi (Coeff i) (pieces i) x = desired i := by
  cases i
  · rw [Subalgebra.tensorEvalPi_apply]
    change S.tensorEval ℤ x ((algebraMap ℤ S 2) ⊗ₜ (3 : ℤ)) = 6
    rw [Subalgebra.tensorEval_tmul]
    change (2 : ℤ) • (3 : ℤ) = 6
    decide
  · rw [Subalgebra.tensorEvalPi_apply]
    change S.tensorEval (ZMod 5) x ((algebraMap ℤ S 3) ⊗ₜ (3 : ZMod 5)) = 4
    rw [Subalgebra.tensorEval_tmul]
    change (3 : ℤ) • (3 : ZMod 5) = 4
    decide

-- The integral and torsion factors are reconstructed from different pure tensors.
example : S.tensorEvalPi (∀ i, Coeff i) assembled false false = (6 : ℤ) ∧
    S.tensorEvalPi (∀ i, Coeff i) assembled true true = (4 : ZMod 5) := by
  have h (x i : Bool) : S.tensorEvalPi (∀ j, Coeff j) assembled x i = desired i := by
    rw [S.tensorEvalPi_piRight_apply Coeff, assembled, AlgEquiv.apply_symm_apply, eval_piece]
  exact ⟨h false false, h true true⟩

private def slotValues (integer : ℤ) (modular : ZMod 5) : (i : Bool) → Coeff i
  | false => integer
  | true => modular

private theorem assembled_eq_sum :
    assembled = (algebraMap ℤ S 2) ⊗ₜ slotValues 3 0 + (algebraMap ℤ S 3) ⊗ₜ slotValues 0 3 := by
  apply (Algebra.TensorProduct.piRight ℤ ℤ S Coeff).injective
  simp only [assembled, AlgEquiv.apply_symm_apply, map_add, Algebra.TensorProduct.piRight_tmul]
  funext i
  cases i
  · simp [pieces, slotValues]
    exact TensorProduct.tmul_zero (R := ℤ) ℤ (algebraMap ℤ S 3)
  · simp [pieces, slotValues]
    exact TensorProduct.tmul_zero (R := ℤ) (ZMod 5) (algebraMap ℤ S 2)

-- Direct evaluation of the two supported pure tensors reads both coefficients of the assembly.
example : S.tensorEvalPi (∀ i, Coeff i) assembled false false = (6 : ℤ) ∧
    S.tensorEvalPi (∀ i, Coeff i) assembled true true = (4 : ZMod 5) := by
  rw [assembled_eq_sum]
  constructor <;> simp only [Subalgebra.tensorEvalPi_apply, map_add, Subalgebra.tensorEval_tmul,
    Pi.add_apply, Pi.smul_apply]
  · change (2 : ℤ) • (3 : ℤ) + (3 : ℤ) • (0 : ℤ) = 6
    decide
  · change (2 : ℤ) • (0 : ZMod 5) + (3 : ℤ) • (3 : ZMod 5) = 4
    decide

example : (fun _ : Bool ↦ desired) ∈ Set.range (S.tensorEvalPi (∀ i, Coeff i)) := by
  apply (S.mem_range_tensorEvalPi_pi_iff Coeff _).mpr
  intro i
  exact ⟨pieces i, funext fun x ↦ eval_piece x i⟩

private theorem eval_constant (z : S ⊗[ℤ] ℤ) :
    S.tensorEval ℤ false z = S.tensorEval ℤ true z := by
  induction z using TensorProduct.inductionOn with
  | tmul f a =>
    obtain ⟨r, hr⟩ := (Algebra.mem_bot (R := ℤ) (x := f.val)).mp f.property
    have h (x : Bool) : f.val x = r := by
      simpa only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using
        (congrFun hr x).symm
    simp only [Subalgebra.tensorEval_tmul, h]
  | add z w hz hw => simp only [map_add, hz, hw]

private def varying : Bool → (i : Bool) → Coeff i := fun x i ↦
  match i with
  | false => if x then (7 : ℤ) else 6
  | true => (4 : ZMod 5)

-- The torsion component is attainable, but the integral component cannot vary with the point.
example : (fun x ↦ varying x true) ∈ Set.range (S.tensorEvalPi (Coeff true)) :=
  ⟨pieces true, funext fun x ↦ eval_piece x true⟩

example : varying ∉ Set.range (S.tensorEvalPi (∀ i, Coeff i)) := by
  intro hv
  obtain ⟨z, hz⟩ := (S.mem_range_tensorEvalPi_pi_iff Coeff varying).mp hv false
  have hfalse : S.tensorEval ℤ false z = 6 := congrFun hz false
  have htrue : S.tensorEval ℤ true z = 7 := congrFun hz true
  have h := eval_constant z
  rw [hfalse, htrue] at h
  exact (by decide : (6 : ℤ) ≠ 7) h

end FunctionEvaluationFiniteProductsTest
