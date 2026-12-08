/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Endomorphisms of a matrix space with trace-zero image are not injective

If a linear map `L` on `n × n` complex matrices (`n` nonempty) takes values in trace-zero matrices,
then `L` has a nonzero kernel: otherwise `L` would be surjective and hit the identity, whose trace is
`n ≠ 0`.

## Main declarations

* `Matrix.exists_ne_zero_map_eq_zero_of_trace_eq_zero`
-/

@[expose] public section

namespace Matrix

/-- A linear endomorphism of `Matrix n n ℂ` (`n` nonempty) whose values all have trace zero kills a
nonzero matrix. -/
theorem exists_ne_zero_map_eq_zero_of_trace_eq_zero {n : Type*} [Fintype n] [Nonempty n]
    (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (htrace : ∀ A : Matrix n n ℂ, Matrix.trace (L A) = 0) :
    ∃ A : Matrix n n ℂ, A ≠ 0 ∧ L A = 0 := by
  classical
  by_contra h
  have hker : ∀ A : Matrix n n ℂ, L A = 0 → A = 0 := by
    intro A hLA
    by_contra hA
    exact h ⟨A, hA, hLA⟩
  have hinj : Function.Injective L := by
    intro A B hAB
    have hz : L (A - B) = 0 := by
      rw [map_sub, hAB, sub_self]
    exact sub_eq_zero.mp (hker (A - B) hz)
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L)).mp hinj
  obtain ⟨B, hB⟩ := hsurj (1 : Matrix n n ℂ)
  have hone : Matrix.trace (1 : Matrix n n ℂ) ≠ 0 := by
    simp [Matrix.trace, Fintype.card_ne_zero]
  apply hone
  rw [← hB]
  exact htrace B

end Matrix
