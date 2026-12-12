/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MPTQSetsPositive
import MathlibExt.Combinatorics.Additive.SmallSumDominantRealSets

open scoped Pointwise
open MetaMathlibExt
open AdditiveCombinatorics.SmallSumDominantSets

example {A : Finset ℝ} (hcard : A.card = 6) : (A + A).card ≤ (A - A).card :=
  card_add_le_card_sub_of_card_eq_six_or_seven A (Or.inl hcard)

example {A : Finset ℝ} (hcard : A.card = 7) : (A + A).card ≤ (A - A).card :=
  card_add_le_card_sub_of_card_eq_six_or_seven A (Or.inr hcard)

example {A : Finset ℝ} (hcard : A.card ≤ 7) (hpos : ∀ a ∈ A, 0 < a) : ¬ IsMPTQSet A := by
  intro hA
  have h := eight_le_card_of_isMPTQSet_of_pos hA hpos
  omega
