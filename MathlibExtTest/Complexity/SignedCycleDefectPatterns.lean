/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignedCycleDefectPatterns
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics Finset
open scoped BigOperators

example {n : ℕ} (b : Fin n → ZMod 2) (j : Fin n) (odd : (∑ i, b i) ≠ 0) :
    IsLeast {c : ℝ | ∃ x : Fin (n+1) → ZMod 2, x 0 = x (Fin.last n) ∧
      c = ∑ i : Fin n, if x i.succ - x i.castSucc - b i = 0 then 0 else 1} 1 := by
  simpa only [ite_eq_right odd] using
    (signed_cycle_defect_patterns b (fun _ => 1) (fun _ => zero_le_one) j (fun _ => le_rfl)).2

-- Labels `(1,0,0)` and weights `(4,1,3)` on a three-cycle.
private noncomputable def w3 : Fin 3 → ℝ := ![4, 1, 3]

private lemma w3_nonneg : ∀ i, 0 ≤ w3 i := by intro i; fin_cases i <;> norm_num [w3]

private lemma w3_least : ∀ i, w3 1 ≤ w3 i := by intro i; fin_cases i <;> norm_num [w3]

-- The pattern `(0,1,0)` is realized.
example : ∃ x : Fin 4 → ZMod 2, x 0 = x (Fin.last 3) ∧
    (fun i : Fin 3 => x i.succ - x i.castSucc - ![1, 0, 0] i) = ![0, 1, 0] :=
  ((signed_cycle_defect_patterns ![1, 0, 0] w3 w3_nonneg 1 w3_least).1 ![0, 1, 0]).mpr
    (by simp [Fin.sum_univ_three])

-- The pattern `(1,1,0)` is not.
example : ¬ ∃ x : Fin 4 → ZMod 2, x 0 = x (Fin.last 3) ∧
    (fun i : Fin 3 => x i.succ - x i.castSucc - ![1, 0, 0] i) = ![1, 1, 0] := by
  rw [(signed_cycle_defect_patterns ![1, 0, 0] w3 w3_nonneg 1 w3_least).1 ![1, 1, 0]]
  simp [Fin.sum_univ_three]

-- The minimum is `1`, the weight of the second edge.
example : IsLeast {c : ℝ | ∃ x : Fin 4 → ZMod 2, x 0 = x (Fin.last 3) ∧
    c = ∑ i : Fin 3, if x i.succ - x i.castSucc - ![1, 0, 0] i = 0 then 0 else w3 i} 1 := by
  have h := (signed_cycle_defect_patterns ![1, 0, 0] w3 w3_nonneg 1 w3_least).2
  have odd : (∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ZMod 2) i) ≠ 0 := by
    simp [Fin.sum_univ_three]
  simpa only [ite_eq_right odd, w3, Matrix.cons_val_one, Matrix.cons_val_zero] using h

-- Even parity, labels `(1,1,0)`: the minimum is `0`.
example : IsLeast {c : ℝ | ∃ x : Fin 4 → ZMod 2, x 0 = x (Fin.last 3) ∧
    c = ∑ i : Fin 3, if x i.succ - x i.castSucc - ![1, 1, 0] i = 0 then 0 else w3 i} 0 := by
  have h := (signed_cycle_defect_patterns ![1, 1, 0] w3 w3_nonneg 1 w3_least).2
  have even : (∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ZMod 2) i) = 0 := by
    simp [Fin.sum_univ_three]; decide
  simpa only [even, ite_true] using h

-- Indexed convention, one edge: the loop labelled `1` is always defective.
example : ¬ ∃ x : Fin 2 → ZMod 2, x 0 = x (Fin.last 1) ∧
    (fun i : Fin 1 => x i.succ - x i.castSucc - ![1] i) = ![0] := by
  rw [(signed_cycle_defect_patterns ![1] (fun _ => 1) (fun _ => zero_le_one) 0
    (fun _ => le_rfl)).1 ![0]]
  simp

-- Indexed convention, two edges between the same two vertices with labels `(1,0)`: exactly one
-- of them is defective, and either one can be.
example : (∃ x : Fin 3 → ZMod 2, x 0 = x (Fin.last 2) ∧
      (fun i : Fin 2 => x i.succ - x i.castSucc - ![1, 0] i) = ![1, 0]) ∧
    (∃ x : Fin 3 → ZMod 2, x 0 = x (Fin.last 2) ∧
      (fun i : Fin 2 => x i.succ - x i.castSucc - ![1, 0] i) = ![0, 1]) ∧
    ¬ (∃ x : Fin 3 → ZMod 2, x 0 = x (Fin.last 2) ∧
      (fun i : Fin 2 => x i.succ - x i.castSucc - ![1, 0] i) = ![0, 0]) ∧
    ¬ (∃ x : Fin 3 → ZMod 2, x 0 = x (Fin.last 2) ∧
      (fun i : Fin 2 => x i.succ - x i.castSucc - ![1, 0] i) = ![1, 1]) := by
  have h := (signed_cycle_defect_patterns ![1, 0] (fun _ => 1) (fun _ => zero_le_one) 0
    (fun _ => le_rfl)).1
  rw [h, h, h, h]
  simp [Fin.sum_univ_two]
