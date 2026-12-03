/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MPTQSetsTwoNegative
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

open MetaMathlibExt
open scoped Pointwise

private theorem rationalExample (A : Finset ℚ) (hA : A.card = 5)
    (hneg : (A.filter (· < 0)).card = 2) : ¬ IsMPTQSet (A.image ((↑) : ℚ → ℝ)) := by
  apply not_isMPTQSet_of_card_five_two_neg
  · simpa only [Finset.card_image_of_injective _ Rat.cast_injective] using hA
  · rw [Finset.filter_image, Finset.card_image_of_injective _ Rat.cast_injective]
    simpa only [Rat.cast_lt_zero] using hneg

-- Shetty–Shankar, Example 3: both signs of two magnitudes occur, and the counts tie.
private def sharedMagnitudes : Finset ℚ := {-16, -4, 4, 8, 16}

example : (sharedMagnitudes * sharedMagnitudes).card = 10 ∧
    (sharedMagnitudes / sharedMagnitudes).card = 10 ∧
    ¬ IsMPTQSet (sharedMagnitudes.image ((↑) : ℚ → ℝ)) :=
  ⟨by decide +kernel, by decide +kernel, rationalExample _ (by decide +kernel) (by decide +kernel)⟩

-- The second balanced example has five distinct magnitudes.
private def distinctMagnitudes : Finset ℚ := {-54, -24, 16, 36, 81}

example : (distinctMagnitudes * distinctMagnitudes).card = 9 ∧
    (distinctMagnitudes / distinctMagnitudes).card = 9 ∧
    ¬ IsMPTQSet (distinctMagnitudes.image ((↑) : ℚ → ℝ)) :=
  ⟨by decide +kernel, by decide +kernel, rationalExample _ (by decide +kernel) (by decide +kernel)⟩

-- In a non-balanced case the mixed quotients are all distinct.
private def distinctQuotients : Finset ℚ := {-5, -2, 1, 3, 7}

example : (distinctQuotients * distinctQuotients).card = 15 ∧
    (distinctQuotients / distinctQuotients).card = 21 ∧
    ¬ IsMPTQSet (distinctQuotients.image ((↑) : ℚ → ℝ)) :=
  ⟨by decide +kernel, by decide +kernel, rationalExample _ (by decide +kernel) (by decide +kernel)⟩

-- No nonzero hypothesis was added to the original statement.
example : ¬ IsMPTQSet (({-2, -1, 0, 4, 8} : Finset ℚ).image ((↑) : ℚ → ℝ)) :=
  rationalExample _ (by decide +kernel) (by decide +kernel)
