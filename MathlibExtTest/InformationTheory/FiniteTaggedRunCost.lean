/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FiniteTaggedRunCost
import Mathlib.Tactic.NormNum

open InformationTheory Finset
open scoped BigOperators

private abbrev chunksFrom := fun (k : ℕ) (b : Bool) (w : List Bool) =>
      w.foldr (fun x g r => if x = b then (if k + 1 ∣ r then 1 else 0) + g (r + 1)
        else g 0) (fun _ : ℕ => (0 : ℕ))

private noncomputable abbrev symbolCost := fun (k n : ℕ) (a : ℝ) => ∑ i ∈ range n, if k + 1 ∣ i then
      a ^ (i + 1) * (1 + ((n : ℝ) - 1 - i) * (1 - a)) else 0

-- Cap two: a full first chunk, a partial continuation, a reset, and a final partial run.
example :
    chunksFrom 1 true [true, true, true, false, true] 0 = 3 ∧
    chunksFrom 1 false [true, true, true, false, true] 0 = 1 := by
  decide

-- Empty word, cap one, a run of exactly the cap, and a run one longer than the cap.
example :
    chunksFrom 0 true [] 0 = 0 ∧ chunksFrom 0 true [true, true] 0 = 2 ∧
    chunksFrom 1 true [true, true] 0 = 1 ∧ chunksFrom 1 true [true, true, true] 0 = 2 := by
  decide

-- Biased rather than uniform: the product weights on the sixteen words matter.
example :
    (∑ x : Fin 4 → Bool, (∏ i, if x i then (1 / 3 : ℝ) else 1 - 1 / 3) *
      ((chunksFrom 1 true (List.ofFn x) 0 : ℝ) +
       (chunksFrom 1 false (List.ofFn x) 0 : ℝ))) = 226 / 81 := by
  calc
    _ = symbolCost 1 4 (1 / 3) + symbolCost 1 4 (1 - 1 / 3) :=
      finite_tagged_run_cost 1 4 (1 / 3)
    _ = _ := by
      norm_num [symbolCost, Finset.sum_range_succ, Nat.dvd_iff_mod_eq_zero]

-- Endpoints: at `p = 0` only the all-zero word has weight, and at `p = 1` only the all-one
-- word; with cap two its run of three bits gives two chunks.
example :
    (∑ x : Fin 3 → Bool, (∏ i, if x i then (0 : ℝ) else 1 - 0) *
      ((chunksFrom 1 true (List.ofFn x) 0 : ℝ) +
       (chunksFrom 1 false (List.ofFn x) 0 : ℝ))) = 2 := by
  rw [finite_tagged_run_cost 1 3 0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

example :
    (∑ x : Fin 3 → Bool, (∏ i, if x i then (1 : ℝ) else 1 - 1) *
      ((chunksFrom 1 true (List.ofFn x) 0 : ℝ) +
       (chunksFrom 1 false (List.ofFn x) 0 : ℝ))) = 2 := by
  rw [finite_tagged_run_cost 1 3 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
