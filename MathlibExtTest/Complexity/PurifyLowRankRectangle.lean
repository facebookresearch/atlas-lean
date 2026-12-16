/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PurifyLowRankRectangle

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol

example (f : Fin 8 → Fin 8 → Bool) (rank : (commMatrix ℝ f).rank ≤ 2)
    (err : ∑ x, (univ.filter fun y => f x y).card ≤ 8) :
    ∃ A B : Finset (Fin 8), 8 ≤ 2 * A.card ∧ 8 ≤ 2 * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, f x y = false := by
  apply purify_low_rank_rectangle f 2 rank
  simp only [Fintype.card_fin]; omega
