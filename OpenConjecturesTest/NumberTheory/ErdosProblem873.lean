/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ErdosProblem873.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ErdosProblem873

example : (Finset.range 2).lcm (fun m => 2 + m) = 6 := by decide
example : (Finset.range 2).lcm (fun m => 4 + m) = 20 := by decide
example : StrictMono (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_lt_add_right h 1
example : blockLcmCount (fun n => n + 1) 3 1 = 2 := by
  have hs : {i : ℕ | (Finset.range 1).lcm (fun m => i + m + 1) < (3 : ℝ)} = {0, 1} := by
    ext i
    simp only [Finset.range_one, Finset.lcm_singleton, Set.mem_ofPred_eq,
      Nat.add_zero, normalize_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_cast
    omega
  unfold blockLcmCount
  rw [hs]
  exact Set.encard_pair (by decide)
example (h : block_lcm_count_subpolynomial_bound) :
    ∃ k : ℕ, ∀ X : ℝ, 0 < X → blockLcmCount (fun n => n + 1) X k < (X ^ (1 : ℝ)).toEReal :=
  h (fun n => n + 1) 1 (by norm_num) (by decide)
    (fun _ _ hh => Nat.add_lt_add_right hh 1)

-- The empty block does not give an admissible finite count for X>1.
example : blockLcmCount (fun n => n + 1) 2 0 = ⊤ := by
  unfold blockLcmCount
  simp only [Finset.range_zero, Finset.lcm_empty]
  norm_num

-- A constant sequence is excluded by strict monotonicity.
-- Its repeated-term LCM count is infinite.
example : blockLcmCount (fun _ => 2) 3 2 = ⊤ := by
  have hterm : (Finset.range 2).lcm (fun _ => (2 : ℕ)) = 2 := by decide
  unfold blockLcmCount
  simp only [hterm]
  norm_num
