/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanSzQMZV

/-!
# Tests of the Schlesinger–Zudilin spanning theorem

The examples apply `MetaMathlibExt.qMZVSpace_zero_eq_span_szQMZV` to positive
first entries, a zero tail, maximal-degree numerators, and the formal Euler
derivative of a nonconstant series.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 3 (`integers-2024-A6-prop-3`).
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanSzQMZV

example : szQMZV [1] ∈ qMZVSpace 0 ∧ szQMZV [1] ≠ 0 := by
  constructor
  · rw [qMZVSpace_zero_eq_span_szQMZV.1]
    exact Submodule.subset_span ⟨[1], by simp, rfl⟩
  · intro h
    have hc := coeff_one_szQMZV_singleton_one
    rw [h, map_zero] at hc
    norm_num at hc

example : szQMZV [1, 0] ∈ qMZVSpace 0 := by
  rw [qMZVSpace_zero_eq_span_szQMZV.1]
  exact Submodule.subset_span ⟨[1, 0], by simp, rfl⟩

example : qMZV [(3, Polynomial.X ^ 3 + 2 * Polynomial.X), (0, Polynomial.C 2)] ∈
    Submodule.span ℚ {f | ∃ k : List ℕ,
      (∀ a ∈ k.head?, 1 ≤ a) ∧ f = szQMZV k} := by
  rw [← qMZVSpace_zero_eq_span_szQMZV.1]
  apply Submodule.subset_span
  refine ⟨[(3, Polynomial.X ^ 3 + 2 * Polynomial.X), (0, Polynomial.C 2)], ?_,
    by simp, rfl⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simpa using Polynomial.natDegree_add_le_of_le
      (by simp : (Polynomial.X ^ 3 : Polynomial ℚ).natDegree ≤ 3)
      (by simp : (2 * Polynomial.X : Polynomial ℚ).natDegree ≤ 3)
  · simp

example : X * derivative (szQMZV [1]) ∈ qMZVSpace 0 ∧
    coeff 1 (X * derivative (szQMZV [1])) = 1 := by
  constructor
  · apply qMZVSpace_zero_eq_span_szQMZV.2
    rw [qMZVSpace_zero_eq_span_szQMZV.1]
    exact Submodule.subset_span ⟨[1], by simp, rfl⟩
  · change coeff (0 + 1) (X * derivative (szQMZV [1])) = 1
    rw [coeff_succ_X_mul, coeff_derivative, coeff_one_szQMZV_singleton_one]
    norm_num

example : X * derivative (szQMZV [2, 0]) ∈ qMZVSpace 0 := by
  apply qMZVSpace_zero_eq_span_szQMZV.2
  rw [qMZVSpace_zero_eq_span_szQMZV.1]
  exact Submodule.subset_span ⟨[2, 0], by simp, rfl⟩

example : (1 : ℚ⟦X⟧) ∈ Submodule.span ℚ {f | ∃ k : List ℕ,
    (∀ a ∈ k.head?, 1 ≤ a) ∧ f = szQMZV k} := by
  rw [← qMZVSpace_zero_eq_span_szQMZV.1]
  exact one_mem_qMZVSpace 0

end MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanSzQMZV
