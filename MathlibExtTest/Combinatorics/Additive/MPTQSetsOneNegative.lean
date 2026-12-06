/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MPTQSetsOneNegative
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

open MetaMathlibExt
open scoped Pointwise

private def positives : Finset ℚ := {1, 2, 4, 8}

private theorem oneNegativeExample (z : ℚ) (hz : z < 0) :
    ¬ IsMPTQSet ((insert z positives).image ((↑) : ℚ → ℝ)) := by
  apply not_isMPTQSet_of_card_five_one_neg
  · rw [Finset.card_image_of_injective _ Rat.cast_injective, Finset.card_insert_of_notMem]
    · decide +kernel
    · have h : z ∉ positives := by
        intro hm
        simp only [positives, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> norm_num at hz
      exact h
  · rw [Finset.filter_image, Finset.card_image_of_injective _ Rat.cast_injective]
    have h : positives.filter (fun x : ℚ => (x : ℝ) < 0) = ∅ := by
      have hp : positives.filter (· < 0) = ∅ := by decide +kernel
      simpa only [Rat.cast_lt_zero] using hp
    have hzreal : (z : ℝ) < 0 := Rat.cast_lt_zero.mpr hz
    simp only [Finset.filter_insert, hzreal, ↓reduceIte, h, Finset.insert_empty, Finset.card_singleton]

/-- The square is already a product, and the two mixed quotient families actually overlap. -/
example : (-2 : ℚ) * -2 ∈ positives * positives ∧
    ¬ Disjoint (positives.image (· / (-2))) (positives.image ((-2) / ·)) ∧
    ((insert (-2) positives) * (insert (-2) positives)).card = (positives * positives).card + 4 ∧
    ((insert (-2) positives) / (insert (-2) positives)).card = (positives / positives).card + 5 ∧
    ¬ IsMPTQSet ((insert (-2) positives).image ((↑) : ℚ → ℝ)) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    oneNegativeExample (-2) (by norm_num)⟩

/-- The square is new: there are five more products and all eight mixed quotients are distinct. -/
example : (-3 : ℚ) * -3 ∉ positives * positives ∧
    Disjoint (positives.image (· / (-3))) (positives.image ((-3) / ·)) ∧
    ((insert (-3) positives) * (insert (-3) positives)).card = (positives * positives).card + 5 ∧
    ((insert (-3) positives) / (insert (-3) positives)).card = (positives / positives).card + 8 ∧
    ¬ IsMPTQSet ((insert (-3) positives).image ((↑) : ℚ → ℝ)) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    oneNegativeExample (-3) (by norm_num)⟩

/-- The statement still applies when zero is present: it is not an extra hypothesis. -/
example : ¬ IsMPTQSet (({-2, 0, 1, 4, 8} : Finset ℚ).image ((↑) : ℚ → ℝ)) := by
  apply not_isMPTQSet_of_card_five_one_neg
  · rw [Finset.card_image_of_injective _ Rat.cast_injective]
    decide +kernel
  · rw [Finset.filter_image, Finset.card_image_of_injective _ Rat.cast_injective]
    simp only [Rat.cast_lt_zero]
    decide +kernel
