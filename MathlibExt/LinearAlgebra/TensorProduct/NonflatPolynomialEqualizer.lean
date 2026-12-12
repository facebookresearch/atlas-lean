/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A tensor equalizer comparison that is not surjective

Evaluation at zero and at two agree after reducing the coefficients modulo two.
The variable then belongs to the equalizer, but its linear coefficient prevents it
from being the image of a tensor with the original integral equalizer.
-/

public section

noncomputable section

open scoped TensorProduct

namespace Polynomial

private abbrev K := ZMod 2
private abbrev A := Polynomial ℤ
private abbrev evalAt (n : ℤ) : A →ₐ[ℤ] ℤ := aeval n

private theorem eval_split (n : ℤ) (p : A) :
    evalAt n p = n * evalAt n p.divX + p.coeff 0 := by
  have h := congrArg (evalAt n) (X_mul_divX_add p)
  simpa [evalAt] using h.symm

private theorem cast_coeff_one_eq_zero (p : AlgHom.equalizer (evalAt 0) (evalAt 2)) :
    ((p.val.coeff 1 : ℤ) : K) = 0 := by
  have he : evalAt 0 p.val = evalAt 2 p.val := p.property
  rw [eval_split 0 p.val, eval_split 2 p.val, zero_mul, zero_add] at he
  have h : evalAt 2 p.val.divX = 0 := by omega
  have hd := eval_split 2 p.val.divX
  rw [h, coeff_divX] at hd
  change 0 = 2 * evalAt 2 p.val.divX.divX + p.val.coeff 1 at hd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨-evalAt 2 p.val.divX.divX, by omega⟩

private theorem cast_eval_eq (p : A) : ((evalAt 0) p : K) = ((evalAt 2) p : K) := by
  rw [eval_split 0 p, eval_split 2 p, zero_mul, zero_add, Int.cast_add, Int.cast_mul]
  rw [show ((2 : ℤ) : K) = 0 by decide, zero_mul, zero_add]

private abbrev extend (n : ℤ) := Algebra.TensorProduct.map (AlgHom.id K K) (evalAt n)

private theorem extend_eq : extend 0 = extend 2 := by
  apply Algebra.TensorProduct.ext'
  intro s p
  apply (Algebra.TensorProduct.rid ℤ K K).injective
  simp only [extend, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.rid_tmul, Algebra.smul_def]
  exact congrArg (fun x : K ↦ x * s) (cast_eval_eq p)

private noncomputable def linearCoefficient : K ⊗[ℤ] A →ₗ[K] K :=
  (Algebra.TensorProduct.rid ℤ K K).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor K K (lcoeff ℤ 1))

private theorem linearCoefficient_tmul (s : K) (p : A) :
    linearCoefficient (s ⊗ₜ[ℤ] p) = ((p.coeff 1 : ℤ) : K) * s := by
  simp only [linearCoefficient, LinearMap.comp_apply,
    TensorProduct.AlgebraTensorModule.lTensor_tmul, AlgEquiv.toLinearMap_apply,
    Algebra.TensorProduct.rid_tmul, lcoeff_apply, Algebra.smul_def]
  rfl

private theorem linearCoefficient_tensorEqualizer (z : K ⊗[ℤ] AlgHom.equalizer (evalAt 0)
    (evalAt 2)) :
    linearCoefficient (AlgHom.tensorEqualizer K K (evalAt 0) (evalAt 2) z).val = 0 := by
  rw [AlgHom.coe_tensorEqualizer]
  induction z using TensorProduct.inductionOn with
  | tmul s p =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change linearCoefficient (s ⊗ₜ[ℤ] p.val) = 0
    rw [linearCoefficient_tmul, cast_coeff_one_eq_zero, zero_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The native tensor equalizer comparison for evaluation at zero and two over `ℤ`
is not surjective after scalar extension to `ZMod 2`. -/
theorem not_surjective_tensorEqualizer_aeval_zero_two :
    ¬ Function.Surjective (AlgHom.tensorEqualizer (ZMod 2) (ZMod 2)
      (aeval (R := ℤ) (0 : ℤ)) (aeval (R := ℤ) (2 : ℤ))) := by
  intro h
  let x : AlgHom.equalizer (extend 0) (extend 2) :=
    ⟨(1 : K) ⊗ₜ[ℤ] X, (AlgHom.mem_equalizer _ _ _).mpr (DFunLike.congr_fun extend_eq _)⟩
  obtain ⟨z, hz⟩ := h x
  have hc := linearCoefficient_tensorEqualizer z
  rw [hz] at hc
  change linearCoefficient ((1 : K) ⊗ₜ[ℤ] X) = 0 at hc
  rw [linearCoefficient_tmul, coeff_X_one, Int.cast_one, mul_one] at hc
  exact (by decide : (1 : K) ≠ 0) hc

end Polynomial
