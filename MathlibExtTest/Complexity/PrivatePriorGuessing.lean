/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrivatePriorGuessing
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (K : Bool → Bool → ℝ) (nn : ∀ i j, 0 ≤ K i j) (mass : ∀ i, (∑ j, K i j) = 1)
    (privateRow : ∀ i h j, K i j ≤ 2 * K h j) : (K false false + K true true) / 2 ≤ 2/3 := by
  let p := fun _ : Bool => (1/2 : ℝ)
  obtain ⟨S, _, _, _, _, _, _, best⟩ := private_prior_guessing p (by intro; norm_num [p])
    (by norm_num [p, Fintype.sum_bool]) 2 (by norm_num)
  have h := best K ⟨nn, mass, privateRow⟩
  have card : (S.card : ℝ) ≤ 2 := by exact_mod_cast (show S.card ≤ 2 by
    simpa using (card_le_univ S))
  simp [p] at h
  norm_num at h
  have den : 0 < 1 + (S.card : ℝ) := by positivity
  have bd : (S.card : ℝ) / (1+S.card) ≤ 2/3 := (div_le_iff₀ den).mpr (by linarith only [card])
  have id : 2 * ((S.card : ℝ) * (1/2)) = S.card := by ring
  norm_num at id; rw [id] at h; linarith only [h,bd]
