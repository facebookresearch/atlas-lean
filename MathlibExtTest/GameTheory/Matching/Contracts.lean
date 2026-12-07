/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Stability
public import Mathlib.Data.Fin.VecNotation

/-! # Tests for matching with contracts

Three finite markets, each checked from the complete table of menus.

* `worked`: two doctors `a = 0`, `b = 1`, two hospitals `h = 0`, `k = 1` and five contracts,
  two of them between `a` and `h` on different terms. Simultaneous updates from the hospital end
  produce successive rejections. The doctor- and hospital-optimal outcomes are different and are
  the only stable sets.
* `complements`: no set is stable. Hospital `0` blocks the empty set only with its two-doctor
  bundle; hospital `1` can also block the empty set, with contract `1` alone.
* `sizeDrop`: one hospital chooses `{c}` whenever `c` is offered and otherwise everything among
  `a, b`. The choice is substitutable and satisfies IRC, but violates the law of aggregate demand.
  Nothing about incentives is claimed for it.
-/

namespace MathlibExtTest.GameTheory.Matching.Contracts

open MathlibExt.GameTheory.Matching.Contracts Market Finset OrderDual

/-! ### A worked market with two terms for one pair -/

/-- Contracts `0, 1` are `(a, h)` on a high and a low term, `2` is `(a, k)`, `3` is `(b, h)`,
`4` is `(b, k)`. Doctor `a` ranks `0 > 2 > 1`, doctor `b` ranks `4 > 3`. Hospital `h` takes one
contract, ranking `1 > 3 > 0`; hospital `k` takes one, ranking `2 > 4`. -/
def worked : Market (Fin 2) (Fin 2) (Fin 5) :=
  Market.ofRanked ![0, 0, 0, 1, 1] ![0, 0, 1, 0, 1]
    (fun d => if d = 0 then [0, 2, 1] else [4, 3]) (by decide)
    (fun h => if h = 0 then [{1}, {3}, {0}] else [{2}, {4}]) (by decide) (by decide)

theorem worked_substitutes : worked.Substitutes := by
  have hL : ∀ h : Fin 2, ∀ A ∈ (if h = 0 then [{1}, {3}, {0}] else [{2}, {4}] :
      List (Finset (Fin 5))), A.card ≤ 1 := by decide
  exact fun h _ _ hST => rankedChoice_substitutes (hL h) hST

/-- Unit demand: doctor `a`'s chosen set is not monotone in the menu (adding `0` to `{2}`
replaces `2`), although rejections are (`rejectD_mono`). -/
theorem worked_unit_demand_switch :
    worked.chooseD {2} = {2} ∧ worked.chooseD {0, 2} = {0} ∧ ¬ worked.chooseD {2} ⊆ worked.chooseD {0, 2} := by
  decide +kernel

/-- Simultaneous updates from `(∅, X)`: the first doctor menu is `{1, 2}` but the hospital menu
is still `X`; contract `1` disappears from that menu on the second update. -/
theorem worked_hospital_trace :
    worked.step ⊥ = ({1, 2}, toDual univ) ∧
      worked.step^[2] ⊥ = ({1, 2}, toDual {0, 2, 3, 4}) ∧
      worked.step^[3] ⊥ = ({1, 2, 3}, toDual {0, 2, 3, 4}) ∧
      worked.step ({1, 2, 3}, toDual {0, 2, 3, 4}) = ({1, 2, 3}, toDual {0, 2, 3, 4}) := by
  decide +kernel

/-- From `(X, ∅)`, the simultaneous doctor-side iteration reaches a fixed point in one step. -/
theorem worked_doctor_trace :
    worked.step ⊤ = (univ, toDual {0, 4}) ∧
      worked.step (univ, toDual {0, 4}) = (univ, toDual {0, 4}) := by
  decide +kernel

theorem worked_doctorOptimal : worked.doctorOptimal = {0, 4} := by decide +kernel

theorem worked_hospitalOptimal : worked.hospitalOptimal = {2, 3} := by decide +kernel

/-- The stable sets, enumerated over all `32` sets of contracts. -/
theorem worked_isStable_iff (Y : Finset (Fin 5)) :
    worked.IsStable Y ↔ Y = {0, 4} ∨ Y = {2, 3} := by
  revert Y
  decide +kernel

/-- Opposed interests: `a` chooses its doctor-optimal contract `0` over `2`, while `h` chooses
`b`'s contract `3` over `a`'s high-term contract `0`. -/
theorem worked_opposed :
    worked.doctorChoice 0 ({0, 4} ∪ {2, 3}) = some 0 ∧
      worked.choose 0 ({0, 4} ∪ {2, 3}) = {3} ∧ worked.choose 1 ({0, 4} ∪ {2, 3}) = {2} := by
  decide +kernel

/-- The general theorems agree with the computation. -/
example : worked.IsStable {0, 4} := worked_doctorOptimal ▸ isStable_doctorOptimal worked_substitutes

example (Z : Finset (Fin 5)) (hZ : worked.IsStable Z) :
    worked.choose 0 ({0, 4} ∪ Z) = worked.choose 0 Z :=
  worked_doctorOptimal ▸ (doctorOptimal_spec worked_substitutes hZ).2 0

/-! ### Complements: no stable set -/

/-- Contract `2 * d + h` is between doctor `d` and hospital `h`. Doctor `0` ranks `h0 > h1`,
doctor `1` ranks `h1 > h0`. Hospital `0` accepts only both doctors together; hospital `1` takes
one doctor, preferring doctor `0`. -/
def complements : Market (Fin 2) (Fin 2) (Fin 4) :=
  Market.ofRanked ![0, 0, 1, 1] ![0, 1, 0, 1]
    (fun d => if d = 0 then [0, 1] else [3, 2]) (by decide)
    (fun h => if h = 0 then [{0, 2}] else [{1}, {3}]) (by decide) (by decide)

/-- The complementary pair violates substitutes: `0` is chosen from `{0, 2}` but not from
`{0}`. -/
theorem complements_not_substitutes : ¬ complements.Substitutes := by
  intro hs
  have := hs 0 {0} {0, 2} (by decide) (show (0 : Fin 4) ∈ complements.choose 0 {0, 2} ∩ {0} by
    decide +kernel)
  revert this
  decide +kernel

/-- The empty set is blocked by hospital `0` with both doctors, and by no single contract of
hospital `0`. -/
theorem complements_bundle_blocks :
    ({0, 2} : Finset (Fin 4)) = complements.choose 0 (∅ ∪ {0, 2}) ∧
      {0, 2} ⊆ complements.chooseD (∅ ∪ {0, 2}) ∧ ({0, 2} : Finset (Fin 4)) ≠ complements.choose 0 ∅ ∧
      ∀ x : Fin 4, complements.choose 0 {x} = ∅ := by
  decide +kernel

/-- No set of contracts is stable. -/
theorem complements_no_stable (Y : Finset (Fin 4)) : ¬ complements.IsStable Y := by
  revert Y
  decide +kernel

/-! ### Substitutes without the law of aggregate demand -/

/-- One hospital and contracts `a = 0`, `b = 1`, `c = 2` with distinct doctors, ranking
`{c} > {a, b} > {a} > {b}`. -/
def sizeDrop : Market (Fin 3) Unit (Fin 3) :=
  Market.ofRanked id (fun _ => ()) (fun d => [d]) (by decide)
    (fun _ => [{2}, {0, 1}, {0}, {1}]) (by decide) (by decide)

/-- The complete menu table: `{c}` whenever `c` is offered, otherwise everything offered. -/
theorem sizeDrop_table (S : Finset (Fin 3)) :
    sizeDrop.choose () S = if 2 ∈ S then {2} else S := by
  revert S
  decide +kernel

theorem sizeDrop_substitutes : sizeDrop.Substitutes := by
  intro h S T
  cases h
  revert S T
  decide +kernel

/-- Adding `c` to `{a, b}` lowers the number of chosen contracts from `2` to `1`. -/
theorem sizeDrop_not_lad : ¬ sizeDrop.LawOfAggregateDemand := by
  intro hl
  have := hl () {0, 1} {0, 1, 2} (by decide)
  revert this
  decide +kernel

theorem sizeDrop_card :
    (sizeDrop.choose () {0, 1}).card = 2 ∧ (sizeDrop.choose () {0, 1, 2}).card = 1 := by
  decide +kernel

/-! ### Reports with repetitions -/

/-- Repeating a contract lower in a doctor's list changes nothing. -/
example : firstOccurrences [0, 2, 0, 1, 2] = ([0, 2, 1] : List (Fin 5)) := by decide

/-! ### Support menus and round conventions -/

/-- At the stable hospital-optimal allocation, the two supporting menus differ; their
intersection recovers the allocation rather than either menu. -/
theorem worked_support :
    worked.supportH {2, 3} = {0, 2, 3, 4} ∧ worked.supportD {2, 3} = {1, 2, 3} ∧
      worked.supportD {2, 3} ∩ worked.supportH {2, 3} = {2, 3} := by
  decide +kernel

/-- The paper uses the new doctor menu immediately, so the first hospital menu already omits
contract `1`; the simultaneous update still offers every contract at that point. -/
example : worked.hmStep ⊥ = ({1, 2}, toDual {0, 2, 3, 4}) ∧
    worked.hmStep ⊥ ≠ worked.step ⊥ := by decide +kernel

example : worked.hmStep^[10] ⊥ = worked.hospitalOffers ∧
    worked.hmStep^[10] ⊤ = worked.doctorOffers := hmStep_endpoints worked_substitutes

/-- In the complements market, hospital `1` and doctor `0` can block the empty allocation
with the singleton `{1}`, although hospital `0` needs a two-contract bundle. -/
example : complements.choose 1 {1} = {1} ∧ complements.chooseD {1} = {1} ∧
    complements.choose 1 (∅ : Finset (Fin 4)) = ∅ := by decide +kernel

end MathlibExtTest.GameTheory.Matching.Contracts
