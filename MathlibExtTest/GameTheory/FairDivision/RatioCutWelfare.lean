/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.RatioCutWelfare
import Mathlib.Tactic

open MathlibExt.GameTheory.RatioCutWelfare

example : (3 + 2 - 4 : ℝ) / (5 + 2)=1 / 7 ∧ 4 + 5 * (1 / 7 : ℝ) = 3 + 2 * (1 - 1 / 7) := by norm_num

-- Tied goods: changing both shares keeps the equal-utility optimum.
example : let a : Fin 2 → ℝ := ![1, 1]; let x : Fin 2 → ℝ := ![1, 0]
    let z : Fin 2 → ℝ := ![0, 1]
    min (∑ i, a i * z i) (∑ i, a i * (1 - z i)) = ∑ i, a i * x i := by
  intro a x z
  have h := optimal a a x (1 / 2) ⟨by norm_num, by norm_num⟩
    (by intro i; fin_cases i <;> simp [x])
    (by intro i; fin_cases i <;> norm_num [a])
    (by simp [a, x, Fin.sum_univ_two])
  exact (h.2 z (by intro i; fin_cases i <;> simp [z])).mpr
    ⟨by simp [a, z, Fin.sum_univ_two], by intro i hi; fin_cases i <;> norm_num [a] at hi⟩

-- A zero-valuation endpoint: the balancing fraction (0 + 0 - 0)/(1 + 0) = 0 is feasible and
-- is the only solution of the balance equation.
example : ((0 : ℝ) + 0 - 0) / (1 + 0) ∈ Set.Icc (0 : ℝ) 1 :=
  (boundary 0 0 1 0 (by norm_num)).1.mpr ⟨by norm_num, by norm_num⟩
example (y : ℝ) : (0 : ℝ) + 1 * y = 0 + 0 * (1 - y) ↔ y = (0 + 0 - 0) / (1 + 0) :=
  (boundary 0 0 1 0 (by norm_num)).2.1 y
