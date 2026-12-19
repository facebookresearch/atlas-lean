/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFiniteSpan
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the finite-span range criterion

Two nonconstant scalar functions give a finite tensor presentation with nonfree
coefficients in `(ℤ/2) × (ℤ/2)`. In contrast, the family of standard vectors in
`ℕ →₀ ℚ` does not lie in any single finitely generated submodule.
-/

open scoped TensorProduct

noncomputable section

namespace FunctionEvaluationFiniteSpanTest

private abbrev B := ZMod 2 × ZMod 2

local instance (priority := 2000) : Module ℤ B := Algebra.toModule

private def left : B := (1, 0)
private def right : B := (0, 1)

example : ¬ Module.Free ℤ B := by
  intro h
  let _ := h
  have ht : (2 : ℤ) • left = 0 := by
    rw [Algebra.smul_def]
    change ((2 : ZMod 2) * 1, (2 : ZMod 2) * 0) = (0, 0)
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    simp only [htwo, zero_mul]
  have hz := (smul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).mp ht
  exact one_ne_zero (congrArg Prod.fst hz)

private def atZero (n : ℕ) : ℤ := if n = 0 then 1 else 0
private def awayFromZero (n : ℕ) : ℤ := if n = 0 then 0 else 1
private def values (n : ℕ) : B := if n = 0 then left else right

private theorem eval_expansion :
    TensorProduct.piScalarRightHom ℤ ℤ B ℕ
      (left ⊗ₜ[ℤ] atZero + right ⊗ₜ[ℤ] awayFromZero) = values := by
  funext n
  by_cases hn : n = 0 <;> simp [atZero, awayFromZero, values, hn]

example : values ∈ (TensorProduct.piScalarRightHom ℤ ℤ B ℕ).range := by
  let b : Bool → B := fun i ↦ if i then right else left
  have hv (n : ℕ) : values n ∈ Submodule.span ℤ (Set.range b) := by
    apply Submodule.subset_span
    by_cases hn : n = 0
    · exact ⟨false, by simp [b, values, hn]⟩
    · exact ⟨true, by simp [b, values, hn]⟩
  obtain ⟨c, hc⟩ := TensorProduct.exists_piScalarRightHom_sum_tmul_eq_of_mem_span b values hv
  exact ⟨∑ i, b i ⊗ₜ[ℤ] c i, hc⟩

example : values 0 = left ∧ values 7 = right ∧ values 0 ≠ values 7 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

example : values ∈ ((⊤ : Subalgebra ℤ (ℕ → ℤ)).tensorEvalPi B).range :=
  (Subalgebra.mem_tensorEvalPi_top_range_iff_exists_fg (R := ℤ) values).mpr
    ((TensorProduct.mem_range_piScalarRightHom_iff (R := ℤ) values).mp ⟨_, eval_expansion⟩)

private def coordinateVector (n : ℕ) : ℕ →₀ ℚ := Finsupp.single n 1

-- Each value has support of size one, but every finite spanning family misses a coordinate.
example : coordinateVector ∉ (TensorProduct.piScalarRightHom ℚ ℚ (ℕ →₀ ℚ) ℕ).range := by
  classical
  intro h
  obtain ⟨P, ⟨g, hg⟩, hP⟩ := (TensorProduct.mem_range_piScalarRightHom_iff (R := ℚ)
    coordinateVector).mp h
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (g.biUnion Finsupp.support)
  let ev : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lapply n
  have hspan : Submodule.span ℚ (g : Set (ℕ →₀ ℚ)) ≤ ev.ker := by
    apply Submodule.span_le.mpr
    intro v hv
    apply LinearMap.mem_ker.mpr
    exact Finsupp.notMem_support_iff.mp fun he ↦ hn (Finset.mem_biUnion.mpr ⟨v, hv, he⟩)
  have hzero := LinearMap.mem_ker.mp (hspan (hg.symm ▸ hP ⟨n, rfl⟩))
  change Finsupp.single n (1 : ℚ) n = 0 at hzero
  rw [Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

end FunctionEvaluationFiniteSpanTest
