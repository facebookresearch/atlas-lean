/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityPatternDependencyCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (A : Fin 2 → Finset (Fin n)) (s : Fin 2 → ℝ)
    (sign : ∀ i, s i = 1 ∨ s i = -1) (repeatLabel : A 0 = A 1) (conflict : s 0 ≠ s 1) :
    ¬ ∃ x : BoolCube n, ∀ i, cubeChi n (A i) x = s i := by
  intro data
  have rel := (parity_pattern_dependency_count A s sign).2.2.mp data univ
  have one : s 0*s 1=1 := by
    simpa only [Fin.prod_univ_two] using rel (by
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro x
      rw [Fin.prod_univ_two,repeatLabel,cubeChi_mul_self])
  rcases sign 0 with h|h <;> rcases sign 1 with k|k <;> first | solve | norm_num [h,k] at one | norm_num [h,k] at conflict
