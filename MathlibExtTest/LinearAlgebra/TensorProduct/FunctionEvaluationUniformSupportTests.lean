/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationUniformSupport
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Fintype.EquivFin

/-!
# Tests for uniform support in tensor evaluation

For polynomial coefficients the monomial indices can vary without bound. The function
`n ↦ X^n` has scalar coordinates in the full function algebra and finite support at each
point but does not lie in the tensor range. A function taking the two values `X^2` and
`X^5` does lie in the range, with an explicit two-term inverse.
-/

open scoped TensorProduct
open Polynomial

noncomputable section

namespace FunctionEvaluationUniformSupportTest

private abbrev S : Subalgebra ℤ (ℕ → ℤ) := ⊤

private abbrev basis : Module.Basis ℕ ℤ (Polynomial ℤ) := basisMonomials ℤ

private theorem basis_power (n : ℕ) : basis n = (X : Polynomial ℤ) ^ n :=
  monomial_one_right_eq_X_pow n

private def unbounded (n : ℕ) : Polynomial ℤ := X ^ n

-- The first two conditions do not imply the uniform support condition.
example :
    (∀ i, (fun n ↦ basis.repr (unbounded n) i) ∈ S) ∧
      (∀ n, ∃ s : Finset ℕ, ∀ i ∉ s, basis.repr (unbounded n) i = 0) ∧
      unbounded ∉ (S.tensorEvalPi (Polynomial ℤ)).range := by
  refine ⟨fun _ ↦ trivial, fun n ↦ ⟨(basis.repr (unbounded n)).support, ?_⟩, ?_⟩
  · intro i hi
    exact Finsupp.notMem_support_iff.mp hi
  · intro h
    obtain ⟨_, s, hs⟩ := (S.mem_tensorEvalPi_range_iff_uniformSupport basis unbounded).mp h
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
    have hzero := hs n hn n
    rw [unbounded, ← basis_power, Module.Basis.repr_self, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero

private def bounded (n : ℕ) : Polynomial ℤ := if n = 0 then basis 2 else basis 5

private abbrev bound : Finset ℕ := {2, 5}

private theorem bounded_support : ∀ i ∉ bound, ∀ n, basis.repr (bounded n) i = 0 := by
  intro i hi n
  have h₂ : i ≠ 2 := fun h ↦ hi (h ▸ (by decide : 2 ∈ bound))
  have h₅ : i ≠ 5 := fun h ↦ hi (h ▸ (by decide : 5 ∈ bound))
  by_cases hn : n = 0
  · rw [bounded, ite_eq_left hn, Module.Basis.repr_self, Finsupp.single_eq_of_ne h₂]
  · rw [bounded, ite_eq_right hn, Module.Basis.repr_self, Finsupp.single_eq_of_ne h₅]

private def boundedRange : (S.tensorEvalPi (Polynomial ℤ)).range :=
  ⟨bounded, (S.mem_tensorEvalPi_range_iff_uniformSupport basis bounded).mpr
    ⟨fun _ ↦ trivial, bound, bounded_support⟩⟩

private def firstIndicator : S := ⟨fun n ↦ if n = 0 then 1 else 0, trivial⟩
private def otherIndicator : S := ⟨fun n ↦ if n = 0 then 0 else 1, trivial⟩

private def expected : S ⊗[ℤ] Polynomial ℤ :=
  firstIndicator ⊗ₜ[ℤ] basis 2 + otherIndicator ⊗ₜ[ℤ] basis 5

private theorem eval_expected : S.tensorEvalPi (Polynomial ℤ) expected = bounded := by
  funext n
  rw [Subalgebra.tensorEvalPi_apply, expected, map_add, Subalgebra.tensorEval_tmul,
    Subalgebra.tensorEval_tmul]
  by_cases hn : n = 0 <;> simp [firstIndicator, otherIndicator, bounded, hn]

-- The bounded-support reconstruction agrees with the explicit tensor sum.
private theorem inverse_value : (S.tensorEvalPiRangeEquiv basis).symm boundedRange = expected := by
  rw [S.tensorEvalPiRangeEquiv_symm_apply_of_support basis boundedRange (fun _ ↦ trivial)
    bound bounded_support]
  apply S.tensorEvalPi_injective basis
  exact (S.tensorEvalPi_reconstruct basis bounded (fun _ ↦ trivial) bound bounded_support).trans
    eval_expected.symm

example : S.tensorEvalPiRangeEquiv basis expected = boundedRange := by
  rw [← inverse_value, AlgEquiv.apply_symm_apply]

example : S.tensorEvalPi (Polynomial ℤ) expected 0 = X ^ 2 ∧
    S.tensorEvalPi (Polynomial ℤ) expected 7 = X ^ 5 := by
  rw [eval_expected]
  simp [bounded, basis_power]

end FunctionEvaluationUniformSupportTest
