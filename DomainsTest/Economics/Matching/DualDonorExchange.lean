/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.DualDonorExchange
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for dual-donor exchange pools and exchanges

The compatibility order puts $O$ above and $AB$ below the incomparable $A$ and $B$. A pool of
incompatible triples admits 2-way exchanges in which the patients swap one donor or both, and
3-way and 4-way exchanges with an $O$ patient, of the triple types of footnote 24 of Ergin,
Sönmez and Ünver; the 4-way exchange uses two triples of one type. A triple counts for its
type in either order of its donors, compatible types have no triples in any pool, and no pool
has a 1-way exchange.
-/

namespace Domains.Economics.Matching.DualDonorExchange.Tests

open Domains.Economics.Matching.DualDonorExchange BloodType

/-! ## Blood types and compatibility -/

example : Fintype.card BloodType = 4 := rfl

example : ∀ X : BloodType, CanDonate O X ∧ CanDonate X AB := by decide

example : ¬ CanDonate A B ∧ ¬ CanDonate B A ∧ ¬ CanDonate A O ∧ ¬ CanDonate AB A := by decide

-- The order is upside down: `O` is the greatest and `AB` the least element.
example : ∀ X : BloodType, X ≤ O ∧ AB ≤ X := by decide

example : ¬ A ≤ B ∧ ¬ B ≤ A := by decide

example : IsCompatibleTriple A O A ∧ IsCompatibleTriple AB A B ∧ ¬ IsCompatibleTriple O A B :=
  by decide

/-! ## Exchange pools -/

-- A compatible type has no triple in any pool.
example (E : ExchangePool) : E.count A O A = 0 :=
  E.count_eq_zero_of_isCompatibleTriple _ _ _ (by decide)

/-- Two triples of type `A - O - B` and one of each of the types `A - A - B`, `B - B - A`,
`B - O - A`, `O - A - B`, `A - B - B`, `B - A - A` and `O - A - A`, each recorded under both
orders of its donors. -/
def sampleCount : BloodType → BloodType → BloodType → ℕ
  | A, O, B | A, B, O => 2
  | A, A, B | A, B, A | B, B, A | B, A, B | B, O, A | B, A, O
  | O, A, B | O, B, A | A, B, B | B, A, A | O, A, A => 1
  | _, _, _ => 0

/-- The pool with the counts `sampleCount`. -/
def samplePool : ExchangePool where
  count := sampleCount
  count_swap := by decide
  count_eq_zero_of_isCompatibleTriple := by decide

-- The incompatible triple `O - A - B` is counted in the pool.
example : samplePool.count O A B = 1 ∧ ¬ IsCompatibleTriple O A B := by decide

/-! ## Exchanges -/

/-- A 2-way exchange: the `A - A - B` and `B - B - A` triples swap their `B` and `A` donors, and
each patient keeps her other donor. -/
def twoWay : Exchange samplePool 2 where
  patient := ![A, B]
  donor := ![![A, B], ![B, A]]
  recipient := ![![0, 1], ![1, 0]]
  card_le_count := by decide
  card_recipient_eq_two := by decide
  canDonate := by decide

/-- A 2-way exchange in which the `A - B - B` and `B - A - A` triples swap both donors. -/
def twoWaySwapBoth : Exchange samplePool 2 where
  patient := ![A, B]
  donor := ![![B, B], ![A, A]]
  recipient := ![![1, 1], ![0, 0]]
  card_le_count := by decide
  card_recipient_eq_two := by decide
  canDonate := by decide

/-- A 3-way exchange of the triple types of footnote 24 of the source: the `O` patient of an
`O - A - B` triple receives the `O` donors of an `A - O - B` and a `B - O - A` triple, which
receive its `A` and `B` donors and each other's `B` and `A` donors. -/
def threeWay : Exchange samplePool 3 where
  patient := ![O, A, B]
  donor := ![![A, B], ![O, B], ![O, A]]
  recipient := ![![1, 2], ![0, 2], ![0, 1]]
  card_le_count := by decide
  card_recipient_eq_two := by decide
  canDonate := by decide

/-- A 4-way exchange of the triple types of footnote 24 of the source: the `O` patient of an
`O - A - A` triple receives the `O` donors of two `A - O - B` triples, whose `A` patients
receive the `A` donors of the `O - A - A` and of a `B - A - A` triple, whose `B` patient
receives the two `B` donors. -/
def fourWay : Exchange samplePool 4 where
  patient := ![O, A, A, B]
  donor := ![![A, A], ![O, B], ![O, B], ![A, A]]
  recipient := ![![1, 2], ![0, 3], ![0, 3], ![1, 2]]
  card_le_count := by decide
  card_recipient_eq_two := by decide
  canDonate := by decide

example : ∃ i l, i ≠ 0 ∧ threeWay.recipient i l = 0 := threeWay.exists_ne_and_recipient_eq 0

-- A triple counts for its type in either order of its donors: the pool's single `O - A - B`
-- triple cannot appear twice, once with each order of its donors.
example (x : Exchange samplePool 2)
    (h₀ : x.patient 0 = O ∧ x.donor 0 0 = A ∧ x.donor 0 1 = B)
    (h₁ : x.patient 1 = O ∧ x.donor 1 0 = B ∧ x.donor 1 1 = A) : False := by
  have hle := x.card_le_count O A B
  have hsub : ({0, 1} : Finset (Fin 2)) ⊆ Finset.univ.filter fun i => x.patient i = O ∧
      (x.donor i 0 = A ∧ x.donor i 1 = B ∨ x.donor i 0 = B ∧ x.donor i 1 = A) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [h₀]
    · simp [h₁]
  have := Finset.card_le_card hsub
  simp [samplePool, sampleCount] at hle this
  omega

-- No pool has a 1-way exchange.
example (E : ExchangePool) : IsEmpty (Exchange E 1) :=
  ⟨fun x => absurd (x.two_le_of_ne_zero one_ne_zero) (by decide)⟩

end Domains.Economics.Matching.DualDonorExchange.Tests
