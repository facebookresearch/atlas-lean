/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.TensorProductProductFiniteGeneration
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Basic

/-! The left `ℤ`-module `ZMod 5` has torsion but is finitely generated. In contrast,
no finite family of left terms covers the universal family of elements of `ℕ[X]`. -/

open scoped TensorProduct

noncomputable section

namespace TensorProductProductFiniteGenerationTests

private abbrev Z := ZMod 5
private abbrev cyclicMap := TensorProduct.piRightHom ℤ ℤ Z (fun _ : ℕ ↦ ℤ)
private def coefficients (i : ℕ) : ℤ := if i = 0 then 2 else 4
private def supplied : Z ⊗[ℤ] (ℕ → ℤ) := (1 : Z) ⊗ₜ[ℤ] coefficients
private def desired (i : ℕ) : Z ⊗[ℤ] ℤ :=
  (TensorProduct.rid ℤ Z).symm (coefficients i : Z)

example : (1 : Z) ≠ 0 ∧ (5 : ℤ) • (1 : Z) = 0 := by decide

/-- The explicitly supplied tensor gives the prescribed native family. -/
example : cyclicMap supplied = desired := by
  funext i
  apply (TensorProduct.rid ℤ Z).injective
  rw [supplied, TensorProduct.piRightHom_tmul, TensorProduct.rid_tmul, desired,
    LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one]

/-- The two native coordinates differ, and neither is zero. -/
example : TensorProduct.rid ℤ Z (cyclicMap supplied 0) = 2 ∧
    TensorProduct.rid ℤ Z (cyclicMap supplied 1) = 4 := by
  simp only [supplied, TensorProduct.piRightHom_tmul, TensorProduct.rid_tmul]
  decide

example : Function.Surjective cyclicMap := TensorProduct.surjective_piRightHom_of_finite _

private abbrev P := Polynomial ℕ
private abbrev universalMap := TensorProduct.piRightHom ℕ ℕ P (fun _ : P ↦ ℕ)
private def universal (p : P) : P ⊗[ℕ] ℕ := (TensorProduct.rid ℕ P).symm p

/-- The universal polynomial family has no preimage under the actual comparison. -/
example : universal ∉ universalMap.range := by
  classical
  rintro ⟨z, hz⟩
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset z
  let bound := s.biUnion (fun x ↦ x.1.support)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset bound
  let p : P := Polynomial.X ^ j
  have he := congrArg (fun y : P → P ⊗[ℕ] ℕ ↦ TensorProduct.rid ℕ P (y p)) hz
  rw [hs] at he
  simp only [map_sum, Finset.sum_apply, TensorProduct.piRightHom_tmul,
    TensorProduct.rid_tmul, universal, LinearEquiv.apply_symm_apply] at he
  have hcoeff := congrArg (Polynomial.lcoeff ℕ j) he
  simp only [map_sum, map_smul] at hcoeff
  have hzero : (∑ x ∈ s, x.2 p • Polynomial.lcoeff ℕ j x.1) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hmem : j ∉ x.1.support := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
    have hc : Polynomial.lcoeff ℕ j x.1 = 0 := Polynomial.notMem_support_iff.mp hmem
    rw [hc, smul_zero]
  rw [hzero] at hcoeff
  have hone : Polynomial.lcoeff ℕ j p = 1 := by
    change (Polynomial.X ^ j : P).coeff j = 1
    simp
  rw [hone] at hcoeff
  exact zero_ne_one hcoeff

example : Function.Surjective (TensorProduct.piRightHom ℤ ℤ Z (fun _ : Z ↦ ℤ)) :=
  (TensorProduct.finite_iff_surjective_piRightHom_self (R := ℤ) (U := Z)).mp inferInstance

end TensorProductProductFiniteGenerationTests
