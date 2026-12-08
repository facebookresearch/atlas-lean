/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SpoofLehmerFactorizationLehmerEquationSolutionsCount
import Mathlib.Tactic.NormNum

/-!
# Tests for counts of solutions of the Lehmer equation

Removing a concrete solution with three or four entries reduces the corresponding total,
odd, or even count by one.

Source: Grant Molnar and Guntas Singh, *Spoof Lehmer Factorizations*, INTEGERS 26 (2026),
Article A33, Theorem 2.
-/

namespace MathlibExtTest.NumberTheory.SpoofLehmerFactorizationLehmerEquationSolutionsCount

open MetaMathlibExt

example : Set.ncard ({x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧
    IsLehmerEquationSolution x} \ {({3, 5, 15} : Multiset ℕ)}) = 75 := by
  have hx : ({3, 5, 15} : Multiset ℕ) ∈ {x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧
      IsLehmerEquationSolution x} := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    exact ⟨by norm_num, 2, by norm_num, by norm_num⟩
  rw [Set.ncard_sdiff_singleton_of_mem hx, lehmerEquation_solutions_count.1]

example : Set.ncard ({x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧
    IsLehmerEquationSolution x ∧ ∀ a ∈ x, Odd a} \ {({3, 5, 17, 255} : Multiset ℕ)}) = 30 := by
  have hx : ({3, 5, 17, 255} : Multiset ℕ) ∈ {x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧
      IsLehmerEquationSolution x ∧ ∀ a ∈ x, Odd a} := by
    refine ⟨by norm_num, by norm_num, ?_, by decide⟩
    exact ⟨by norm_num, 2, by norm_num, by norm_num⟩
  rw [Set.ncard_sdiff_singleton_of_mem hx, lehmerEquation_solutions_count.2.1]

example : Set.ncard ({x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧
    IsLehmerEquationSolution x ∧ ∀ a ∈ x, Even a} \ {({2, 4, 10, 80} : Multiset ℕ)}) = 44 := by
  have hx : ({2, 4, 10, 80} : Multiset ℕ) ∈ {x : Multiset ℕ | 2 ≤ x.card ∧ x.card ≤ 6 ∧
      IsLehmerEquationSolution x ∧ ∀ a ∈ x, Even a} := by
    refine ⟨by norm_num, by norm_num, ?_, by decide⟩
    exact ⟨by norm_num, 3, by norm_num, by norm_num⟩
  rw [Set.ncard_sdiff_singleton_of_mem hx, lehmerEquation_solutions_count.2.2]

end MathlibExtTest.NumberTheory.SpoofLehmerFactorizationLehmerEquationSolutionsCount
