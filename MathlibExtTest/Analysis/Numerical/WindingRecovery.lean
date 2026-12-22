/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.WindingRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Numerical

open MathlibExt.Analysis.Numerical Finset

-- Only step 2 reaches the threshold at noise 1/20. The four
-- displacement budgets add to exactly one turn.
private noncomputable def budget (i : ℕ) : ℝ := if i = 2 then 2 / 5 else 1 / 5

private theorem nonneg (i : ℕ) (_ : i < 4) : 0 ≤ budget i := by
  unfold budget
  split <;> norm_num

private theorem total : ∑ i ∈ range 4, budget i = 1 := by
  norm_num [budget, sum_range_succ]

example (ε : ℝ) (he : 0 ≤ ε) :
    (∀ y u v, WindingCompatible 4 budget ε y u → WindingCompatible 4 budget ε y v → u = v) ↔
      ε < 1 / 20 := by
  rw [winding_identifiable_iff nonneg he, total, or_iff_right (lt_irrefl _)]
  constructor
  · intro h
    have h₂ := h 2 (by decide)
    norm_num [budget] at h₂
    linarith
  · intro h i _
    unfold budget
    split <;> linarith

example : ∃ y, WindingCompatible 4 budget (1 / 20) y 0 ∧ WindingCompatible 4 budget (1 / 20) y 1 :=
  exists_ambiguous_winding nonneg (by norm_num) total.ge (k := 2) (by decide) (by norm_num [budget])

-- One large step does not suffice when the total budget is below a full turn.
example (ε : ℝ) (he : 0 ≤ ε) (y : ℕ → ℝ) (u v : ℤ)
    (hu : WindingCompatible 1 (fun _ => 3 / 4) ε y u)
    (hv : WindingCompatible 1 (fun _ => 3 / 4) ε y v) : u = v := by
  apply (winding_identifiable_iff (N := 1) (B := fun _ => 3 / 4) (by intros; norm_num) he).2
    (Or.inl (by norm_num)) y u v hu hv

end MathlibExtTest.Analysis.Numerical
