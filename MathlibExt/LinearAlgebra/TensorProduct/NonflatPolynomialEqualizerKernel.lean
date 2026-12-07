/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A nonzero kernel element of a tensor equalizer comparison

For evaluation at zero and two into `ZMod 4`, the integral polynomial equalizer contains
`2X` and every member has even linear coefficient. After scalar extension to `ZMod 2`,
the unit tensor of `2X` is nonzero in the source, detected by half the linear coefficient,
but becomes zero under the native algebra equalizer comparison.
-/

public section

noncomputable section

open scoped TensorProduct

namespace Polynomial

private abbrev A := Polynomial ℤ
private abbrev K := ZMod 2
private abbrev Q := ZMod 4
private abbrev ev (x : Q) : A →ₐ[ℤ] Q := aeval x
private abbrev E := AlgHom.equalizer (ev 0) (ev 2)

private theorem eval_split (x : Q) (p : A) :
    ev x p = x * ev x p.divX + (p.coeff 0 : ℤ) := by
  have h := congrArg (ev x) (X_mul_divX_add p)
  simpa [ev] using h.symm

private theorem even_linearCoeff (p : E) : (2 : ℤ) ∣ p.val.coeff 1 := by
  have h : ev 0 p.val = ev 2 p.val := p.property
  rw [eval_split 0 p.val, eval_split 2 p.val, zero_mul, zero_add] at h
  have hn : 2 * ev 2 p.val.divX = 0 := by
    apply add_right_cancel (b := (p.val.coeff 0 : Q))
    rw [zero_add]
    exact h.symm
  rw [eval_split 2 p.val.divX, mul_add, ← mul_assoc, show (2 : Q) * 2 = 0 by decide,
    zero_mul, zero_add, coeff_divX] at hn
  have hz : ((2 * p.val.coeff 1 : ℤ) : Q) = 0 := by
    rw [Int.cast_mul]
    exact hn
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  exact ⟨k, by omega⟩

private def doubling : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

private theorem doubling_injective : Function.Injective doubling := by
  intro x y h
  change 2 * x = 2 * y at h
  omega

private def coeffOne : E →ₗ[ℤ] ℤ := (lcoeff ℤ 1).comp (Subalgebra.val E).toLinearMap

private theorem coeffOne_mem (p : E) : coeffOne p ∈ doubling.range := by
  obtain ⟨k, hk⟩ := even_linearCoeff p
  exact ⟨k, hk.symm⟩

private def halfCoeff : E →ₗ[ℤ] ℤ :=
  (LinearEquiv.ofInjective doubling doubling_injective).symm.toLinearMap.comp
    (coeffOne.codRestrict doubling.range coeffOne_mem)

private theorem double_halfCoeff (p : E) : doubling (halfCoeff p) = coeffOne p :=
  congrArg Subtype.val ((LinearEquiv.ofInjective doubling doubling_injective).apply_symm_apply
    ((coeffOne.codRestrict doubling.range coeffOne_mem) p))

private def twiceX : E := ⟨C 2 * X, by
  change ev 0 (C 2 * X) = ev 2 (C 2 * X)
  simp only [ev, map_mul, aeval_C, aeval_X]
  decide⟩

private theorem halfCoeff_twiceX : halfCoeff twiceX = 1 := by
  apply doubling_injective
  rw [double_halfCoeff]
  change (C 2 * X : A).coeff 1 = 2
  rw [coeff_C_mul_X, ite_eq_left rfl]

private def detector : K ⊗[ℤ] E →ₗ[K] K :=
  (Algebra.TensorProduct.rid ℤ K K).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor K K halfCoeff)

/-- The integral equalizer of evaluation at zero and two into `ZMod 4` contains `2X`, whose
unit tensor over `ZMod 2` is a nonzero kernel element of the native comparison. -/
theorem exists_tmul_ne_zero_tensorEqualizer_aeval_zmod_eq_zero :
    ∃ p : AlgHom.equalizer (aeval (R := ℤ) (0 : ZMod 4)) (aeval (R := ℤ) (2 : ZMod 4)),
      p.val = C (2 : ℤ) * X ∧ (1 : ZMod 2) ⊗ₜ[ℤ] p ≠ 0 ∧
        AlgHom.tensorEqualizer (ZMod 2) (ZMod 2) (aeval (R := ℤ) (0 : ZMod 4))
          (aeval (R := ℤ) (2 : ZMod 4)) ((1 : ZMod 2) ⊗ₜ[ℤ] p) = 0 := by
  refine ⟨twiceX, rfl, ?_, ?_⟩
  · intro h
    have he := congrArg detector h
    simp only [detector, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
      AlgEquiv.toLinearMap_apply, halfCoeff_twiceX, Algebra.TensorProduct.rid_tmul,
      one_smul, map_zero] at he
    exact (by decide : (1 : K) ≠ 0) he
  · apply Subtype.ext
    rw [AlgHom.coe_tensorEqualizer, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (1 : K) ⊗ₜ[ℤ] (algebraMap ℤ A 2 * X) = 0
    rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def,
      show algebraMap ℤ K 2 = 0 by decide,
      zero_mul, TensorProduct.zero_tmul]

end Polynomial
