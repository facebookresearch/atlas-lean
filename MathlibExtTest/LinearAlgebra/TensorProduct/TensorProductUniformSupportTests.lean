/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.TensorProductUniformSupport
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Fintype.EquivFin

/-!
# Uniform monomial support over an infinite dependent product

The blocks `Fin (i + 1) → ℚ` carry tensor values with two monomial coordinates.
The comparison admits the bounded family but not the family using `X^i` in block `i`.
-/

open scoped TensorProduct

noncomputable section

namespace TensorProductUniformSupportTests

private abbrev B := Polynomial ℚ
private abbrev Block (i : ℕ) := Fin (i + 1) → ℚ
private abbrev basis := Polynomial.basisMonomials ℚ
private abbrev comparison := TensorProduct.piRightHom ℚ ℚ B Block

private def firstPart (i : ℕ) : Block i := fun _ ↦ if i = 0 then 2 else 5
private def thirdPart (i : ℕ) : Block i := fun _ ↦ if i = 0 then 3 else 7

private def source : B ⊗[ℚ] (∀ i, Block i) :=
  basis 1 ⊗ₜ[ℚ] firstPart + basis 3 ⊗ₜ[ℚ] thirdPart

private def bounded (i : ℕ) : B ⊗[ℚ] Block i :=
  basis 1 ⊗ₜ[ℚ] firstPart i + basis 3 ⊗ₜ[ℚ] thirdPart i

/-- An explicit input supplies the bounded family under the native comparison. -/
example : comparison source = bounded := by
  simp only [source, map_add, TensorProduct.piRightHom_tmul, Pi.add_def]
  rfl

private abbrev coordinates (i : ℕ) :=
  TensorProduct.equivFinsuppOfBasisLeft (N := Block i) basis

private theorem bounded_coordinates (i : ℕ) (k : ℕ) : coordinates i (bounded i) k =
    (if 1 = k then firstPart i else 0) + (if 3 = k then thirdPart i else 0) := by
  simp only [bounded, map_add, Finsupp.add_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self_apply]
  split_ifs <;> simp

/-- The actual comparison output has two nonzero coordinates in each selected block. -/
example : coordinates 0 (comparison source 0) 1 0 = 2 ∧
    coordinates 0 (comparison source 0) 3 0 = 3 ∧
    coordinates 5 (comparison source 5) 1 0 = 5 ∧
    coordinates 5 (comparison source 5) 3 0 = 7 := by
  simp only [source, map_add, Pi.add_apply, TensorProduct.piRightHom_tmul, Finsupp.add_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self_apply]
  simp [firstPart, thirdPart]

/-- The finite set `{1,3}` gives a range witness via the support criterion. -/
example : bounded ∈ comparison.range := by
  apply (TensorProduct.mem_range_piRightHom_iff_uniformSupport basis Block bounded).mpr
  refine ⟨{1, 3}, fun i j hj ↦ ?_⟩
  by_contra h
  have h' : j ≠ 1 ∧ j ≠ 3 := by simpa using h
  have hz := Finsupp.mem_support_iff.mp hj
  exact hz (by simp [bounded_coordinates, Ne.symm h'.1, Ne.symm h'.2])

private def unbounded (i : ℕ) : B ⊗[ℚ] Block i :=
  ((Polynomial.X : B) ^ i) ⊗ₜ[ℚ] (fun _ ↦ 1)

private theorem unbounded_coordinate (i : ℕ) : coordinates i (unbounded i) i 0 = 1 := by
  have hb : (Polynomial.X : B) ^ i = basis i := Polynomial.X_pow_eq_monomial i
  rw [unbounded, hb, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

/-- No uniform finite set contains the native monomial labels of the unbounded family. -/
example : unbounded ∉ comparison.range := by
  intro h
  obtain ⟨s, hs⟩ :=
    (TensorProduct.mem_range_piRightHom_iff_uniformSupport basis Block unbounded).mp h
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
  apply hi
  apply hs i
  apply Finsupp.mem_support_iff.mpr
  intro hz
  have hzero := congrFun hz (0 : Fin (i + 1))
  rw [unbounded_coordinate] at hzero
  exact one_ne_zero hzero

-- Bound the actual output supports directly, using only the native tensor formulas.
private theorem comparison_support_bound (z : B ⊗[ℚ] (∀ i, Block i)) :
    ∃ s : Finset ℕ, ∀ i j, j ∉ s → coordinates i (comparison z i) j = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul u n =>
    refine ⟨(basis.repr u).support, fun i j hj ↦ ?_⟩
    rw [TensorProduct.piRightHom_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      Finsupp.notMem_support_iff.mp hj, zero_smul]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun i j hj ↦ ?_⟩
    have hjs : j ∉ s := fun h ↦ hj (Finset.mem_union_left t h)
    have hjt : j ∉ t := fun h ↦ hj (Finset.mem_union_right s h)
    simp only [map_add, Pi.add_apply, Finsupp.add_apply, hs i j hjs, ht i j hjt, add_zero]

example (z : B ⊗[ℚ] (∀ i, Block i)) : comparison z ≠ unbounded := by
  intro h
  obtain ⟨s, hs⟩ := comparison_support_bound z
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
  have hz := hs i i hi
  rw [h] at hz
  have h₀ := congrFun hz (0 : Fin (i + 1))
  rw [unbounded_coordinate] at h₀
  exact one_ne_zero h₀

end TensorProductUniformSupportTests
