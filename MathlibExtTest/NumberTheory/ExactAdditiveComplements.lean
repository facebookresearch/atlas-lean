/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExactAdditiveComplements
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

open Filter
open MathlibExt.NumberTheory.ExactAdditiveComplementsErdosProblem785Wanted

example : exactComplementsExcessDiverges := exactComplementsExcessDiverges_holds

-- An ordinary client can request an arbitrary excess threshold without changing the starting
-- index of either counting function. Check the result with the two complements interchanged.
example (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (ha : 0 ∉ A) (hb : 0 ∉ B)
    (hc : ∀ᶠ m : ℕ in atTop, ∃ a ∈ A, ∃ b ∈ B, a + b = m)
    (hr : Tendsto (fun x : ℕ ↦ (countingFunction A x * countingFunction B x : ℝ) / x)
      atTop (nhds 1)) (k : ℝ) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) + k ≤ countingFunction A x * countingFunction B x := by
  have hc' : ∀ᶠ m : ℕ in atTop, ∃ b ∈ B, ∃ a ∈ A, b + a = m := by
    filter_upwards [hc] with m hm
    obtain ⟨a, ha', b, hb', hsum⟩ := hm
    exact ⟨b, hb', a, ha', by simpa only [add_comm] using hsum⟩
  have hr' : Tendsto (fun x : ℕ ↦ (countingFunction B x * countingFunction A x : ℝ) / x)
      atTop (nhds 1) := by
    simpa only [mul_comm] using hr
  have h := exactComplementsExcessDiverges_holds B A hB hA hb ha hc' hr'
  filter_upwards [tendsto_atTop.mp h k] with x hx
  rw [mul_comm (countingFunction B x : ℝ) (countingFunction A x : ℝ)] at hx
  linarith only [hx]
