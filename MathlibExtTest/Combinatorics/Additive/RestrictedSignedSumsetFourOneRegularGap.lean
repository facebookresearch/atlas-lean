/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Fin.Basic
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetFourOneRegularGap

open Finset MetaMathlibExt

private def sampleCoeff (omitted : ℤ) (negative : Finset ℤ) (z : ℤ) : ℤ :=
  if z = omitted then 0 else if z ∈ negative then -1 else 1

-- Enumerate independently by the omitted element and the subset receiving negative signs.
private def samples (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A.powerset).image fun (omitted, negative) => ∑ z ∈ A, sampleCoeff omitted negative z * z

private theorem sample_card_le (A : Finset ℤ) (hA : A.card = 5) :
    (samples A).card ≤ (restrictedSignedSumset 4 A).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨⟨omitted, negative⟩, hp, rfl⟩ := Finset.mem_image.mp hx
  have ho : omitted ∈ A := (Finset.mem_product.mp hp).1
  refine (mem_restrictedSignedSumset_iff _ _ _).2 ⟨sampleCoeff omitted negative, ?_, ?_, rfl⟩
  · intro z _
    by_cases h : z = omitted <;> by_cases h' : z ∈ negative <;> simp [sampleCoeff, h, h']
  · calc
      (∑ z ∈ A, |sampleCoeff omitted negative z|) = ∑ z ∈ A.erase omitted, (1 : ℤ) := by
        have hz : sampleCoeff omitted negative omitted = 0 := by simp [sampleCoeff]
        rw [← Finset.sum_erase_add A (fun z => |sampleCoeff omitted negative z|) ho,
          hz, abs_zero, add_zero]
        apply Finset.sum_congr rfl
        intro z hz
        have hne := (Finset.mem_erase.mp hz).1
        by_cases h : z ∈ negative <;> simp [sampleCoeff, hne, h] <;> decide
      _ = 4 := by simp [Finset.card_erase_of_mem ho, hA]

-- The computed lower bounds cover both first-gap cases.
example : 35 ≤ (restrictedSignedSumset 4 {1, 3, 4, 5, 6}).card ∧
    43 ≤ (restrictedSignedSumset 4 {1, 3, 4, 7, 8}).card := by
  constructor <;> exact le_trans (by decide +kernel) (sample_card_le _ (by decide))

-- The second-gap cases include both possible outcomes after the first collision.
example : 33 ≤ (restrictedSignedSumset 4 {1, 2, 4, 5, 6}).card ∧
    45 ≤ (restrictedSignedSumset 4 {1, 2, 4, 7, 11}).card ∧
    39 ≤ (restrictedSignedSumset 4 {1, 2, 4, 5, 9}).card := by
  refine ⟨?_, ?_, ?_⟩ <;> exact le_trans (by decide +kernel) (sample_card_le _ (by decide))

-- Both third-gap cases, and the last-gap case.
example : 33 ≤ (restrictedSignedSumset 4 {1, 2, 3, 5, 6}).card ∧
    41 ≤ (restrictedSignedSumset 4 {1, 2, 5, 7, 8}).card ∧
    31 ≤ (restrictedSignedSumset 4 {1, 2, 3, 4, 6}).card := by
  refine ⟨?_, ?_, ?_⟩ <;> exact le_trans (by decide +kernel) (sample_card_le _ (by decide))

-- The public API applies when the unique regular gap is the last one, 6 - 4 = 2.
example : ((restrictedSignedSumset 4 (orderedFinset ![1, 2, 3, 4, 6])).card : ℤ) ≥ 26 :=
  card_restrictedSignedSumset_four_ge_of_one_regular_gap ![1, 2, 3, 4, 6]
    (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide) (by decide)
