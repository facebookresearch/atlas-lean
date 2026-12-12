/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.LowestScores

-- A tie at the cutoff must not overfill the quota.
example : (({1, 2, 3} : Finset ℕ).lowestScores (fun _ => 0) 2).card = 2 := by
  rw [(Finset.lowestScores_spec ..).2.1]
  decide

-- A strictly cheaper point must be chosen regardless of the initial enumeration.
example : ({1, 2} : Finset ℕ).lowestScores id 1 = {1} := by
  obtain ⟨hs, hc, hr⟩ := Finset.lowestScores_spec ({1, 2} : Finset ℕ) id 1
  have hc' : (({1, 2} : Finset ℕ).lowestScores id 1).card = 1 := hc.trans (by decide)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc'
  rw [ha] at hs hr ⊢
  have hm := hs (Finset.mem_singleton_self a)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · rfl
  · exact False.elim ((by decide : ¬ (2 : ℕ) ≤ 1) (hr 2 (by simp) 1 (by simp) (by simp)))
