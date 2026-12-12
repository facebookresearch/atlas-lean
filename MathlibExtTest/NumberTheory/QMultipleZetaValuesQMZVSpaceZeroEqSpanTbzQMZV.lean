/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanTbzQMZV

/-!
# Tests of the Takeyama–Bradley–Zhao spanning theorem

The examples use barred and numbered first letters, an ordinary one in the
tail, and general numerator polynomials whose degree equals their weight,
including a zero-weight tail. The empty word supplies the unit.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 6 (`integers-2024-A6-prop-6`).
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanTbzQMZV

example : tbzQMZV [none, some 1] ∈ qMZVSpace 0 := by
  rw [qMZVSpace_zero_eq_span_tbzQMZV]
  exact Submodule.subset_span ⟨[none, some 1], by simp, by simp, rfl⟩

example : tbzQMZV [some 3, some 1, none] ∈ qMZVSpace 0 := by
  rw [qMZVSpace_zero_eq_span_tbzQMZV]
  exact Submodule.subset_span ⟨[some 3, some 1, none], by simp, by simp, rfl⟩

example : (1 : ℚ⟦X⟧) ∈ Submodule.span ℚ {f | ∃ k : List (Option ℕ),
    (∀ j ∈ k, ∀ kⱼ ∈ j, 1 ≤ kⱼ) ∧ k.head? ≠ some (some 1) ∧ f = tbzQMZV k} := by
  rw [← qMZVSpace_zero_eq_span_tbzQMZV]
  exact one_mem_qMZVSpace 0

example : qMZV [(2, Polynomial.X ^ 2)] ∈ Submodule.span ℚ {f | ∃ k : List (Option ℕ),
    (∀ j ∈ k, ∀ kⱼ ∈ j, 1 ≤ kⱼ) ∧ k.head? ≠ some (some 1) ∧ f = tbzQMZV k} := by
  rw [← qMZVSpace_zero_eq_span_tbzQMZV]
  exact Submodule.subset_span ⟨[(2, Polynomial.X ^ 2)], by simp, by simp, rfl⟩

example : qMZV [(2, Polynomial.X ^ 2 + Polynomial.X), (0, Polynomial.C 3),
    (1, 1 + Polynomial.X)] ∈ Submodule.span ℚ {f | ∃ k : List (Option ℕ),
      (∀ j ∈ k, ∀ kⱼ ∈ j, 1 ≤ kⱼ) ∧ k.head? ≠ some (some 1) ∧ f = tbzQMZV k} := by
  rw [← qMZVSpace_zero_eq_span_tbzQMZV]
  apply Submodule.subset_span
  refine ⟨[(2, Polynomial.X ^ 2 + Polynomial.X), (0, Polynomial.C 3),
    (1, 1 + Polynomial.X)], ?_, by simp, rfl⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa using Polynomial.natDegree_add_le_of_le
      (by simp : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤ 2)
      (by simp : (Polynomial.X : Polynomial ℚ).natDegree ≤ 2)
  · simp
  · simp

end MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanTbzQMZV
