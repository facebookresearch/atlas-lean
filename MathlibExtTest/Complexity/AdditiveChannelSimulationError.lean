/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdditiveChannelSimulationError
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {G : Type*} [Fintype G] [AddCommGroup G] (p q : G → ℝ)
    (hp : ∀ i, 0 ≤ p i) (mp : (∑ i, p i) = 1) (hq : ∀ i, 0 ≤ q i) (mq : (∑ i, q i) = 1)
    (K : G → G → ℝ) (nn : ∀ x y, 0 ≤ K x y) (rows : ∀ x, (∑ y, K x y) = 1)
    (simulates : ∀ x y, (∑ z, p (z - x) * K z y) = q (y - x)) :
    ∃ r : G → ℝ, ((∀ i, 0 ≤ r i) ∧ (∑ i, r i) = 1) ∧ ∀ y, (∑ z, p z * r (y - z)) = q y := by
  obtain ⟨_, r, h, _, _, worst, iffZero, _⟩ := additive_channel_simulation_error p q hp mp hq mq
  obtain ⟨x, bound⟩ := worst K (fun x => ⟨nn x, rows x⟩)
  simp only [simulates, sub_self, abs_zero, sum_const_zero, zero_div] at bound
  obtain ⟨s, law, eq⟩ := iffZero.mp (le_antisymm bound (div_nonneg
    (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)))
  exact ⟨s, law, congrFun eq⟩
