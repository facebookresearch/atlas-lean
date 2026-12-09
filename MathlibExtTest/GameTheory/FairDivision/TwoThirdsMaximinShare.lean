/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.TwoThirdsMaximinShare
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for two-thirds maximin share allocations

* The ratio `2n / (3n - 1)` for one to four agents: `1`, `4/5`, `3/4` and `8/11`, and it exceeds
  `2/3`.
* Three agents with nonnegative values on five goods: a complete allocation gives every agent at
  least three quarters of its maximin share, and one gives every agent at least two thirds.
* The α-MMS predicates: at `α = 1` they give the MMS predicate, and outside `(0, 1]` they are false.
-/

open MathlibExt.GameTheory.FairDivision.Indivisible

namespace MathlibExtTest.GameTheory.FairDivision.TwoThirdsMaximinShare

example : mmsRatio 1 = 1 ∧ mmsRatio 2 = 4 / 5 ∧ mmsRatio 3 = 3 / 4 ∧ mmsRatio 4 = 8 / 11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [mmsRatio]

example : 2 / 3 < mmsRatio 100 := two_thirds_lt_mmsRatio (by norm_num)

-- Three agents and five goods.
private def vals : Fin 3 → Fin 5 → ℝ :=
  ![![5, 4, 3, 2, 1], ![1, 1, 1, 1, 1], ![0, 3, 3, 0, 3]]

private theorem vals_nonneg : ∀ i g, 0 ≤ vals i g := by
  intro i g
  fin_cases i <;> fin_cases g <;> norm_num [vals]

-- A complete allocation gives every agent at least `2 · 3 / (3 · 3 - 1) = 3/4` of its maximin share.
example : ∃ A : Fin 5 → Fin 3, ∀ i, 3 / 4 * maximinShare vals i ≤ value vals A i := by
  obtain ⟨⟨A, hA⟩, -⟩ := exists_alphaMMS_two_thirds vals vals_nonneg
  rw [(alphaMMSPredicates vals).2.1] at hA
  refine ⟨A, fun i => ?_⟩
  have := hA.2.2 i
  norm_num [Fintype.card_fin] at this
  exact this

-- And one gives every agent at least two thirds of its maximin share.
example : ∃ A : Fin 5 → Fin 3, ∀ i, 2 / 3 * maximinShare vals i ≤ value vals A i := by
  obtain ⟨-, A, hA⟩ := exists_alphaMMS_two_thirds vals vals_nonneg
  rw [(alphaMMSPredicates vals).2.1] at hA
  exact ⟨A, hA.2.2⟩

-- At `α = 1` the α-MMS predicate is the MMS predicate.
example (A : Fin 5 → Fin 3) :
    (alphaMMSPredicates vals).1.2 A ↔ (alphaMMSPredicates vals).1.1 1 A :=
  (alphaMMSPredicates vals).2.2 A

-- The α-MMS predicate is false for `α = 0`.
example (A : Fin 5 → Fin 3) : ¬ (alphaMMSPredicates vals).1.1 0 A := by
  rw [(alphaMMSPredicates vals).2.1]
  exact fun h => lt_irrefl _ h.2.1.1

end MathlibExtTest.GameTheory.FairDivision.TwoThirdsMaximinShare
