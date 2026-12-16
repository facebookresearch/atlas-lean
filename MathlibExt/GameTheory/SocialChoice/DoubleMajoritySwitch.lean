/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Ballot-switch budgets for a popular threshold and a district quota -/

@[expose] public section
namespace MathlibExt.GameTheory.DoubleMajoritySwitch
open Finset

/-- **Sufficient ballot changes for a two-threshold motion.** The finite set $S$ consists
of no ballots switched to yes. A popular shortfall $P$ requires at least $P$ switches.
District $i$ still needs $d_i$ votes, and $A_i$ lists its switchable ballots. A seat
already secured has zero shortfall. The motion needs at least $k$ secured districts;
thresholds already incorporate the rule used for tied votes. Each switch costs one unit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, describes voting by
plurality. The combined vote and district requirement is defined here. -/
def passes {I X : Type*} [Fintype I] [DecidableEq X] (A : I → Finset X)
    (d : I → ℕ) (P k : ℕ) (S : Finset X) := P ≤ S.card ∧
  k ≤ (univ.filter fun i => d i ≤ (S ∩ A i).card).card

/-- **The two vote requirements cost the larger shortfall, not their sum.** Assume the
switchable ballot pools of all finitely many districts are disjoint, the popular shortfall fits in
the total pool, and at least $k$ districts have enough switchable ballots. Let $L$ be
the least sum of district shortfalls over $k$ such districts. Exactly the switch counts
from $\max(P,L)$ through the total number of switchable ballots can pass the motion.
Moreover, a prescribed eligible roster of $k$ districts can all be secured with *exactly*
$B$ switches whenever $B$ covers both the popular shortfall and the sum for that roster
and does not exceed the available supply. Other seats may also pass. The result is about
repairing an existing tally; it does not assume that unchangeable ballots can be reassigned.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, concerns vote counts.
The simultaneous repair budget with restricted switchable ballots is proved here. -/
theorem budget {I X : Type*} [Fintype I] [DecidableEq X] (A : I → Finset X)
    (disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (d : I → ℕ) (P k : ℕ) :
    let all := univ.biUnion A; let can := univ.filter fun i => d i ≤ (A i).card
    let targets := can.powersetCard k; let cost := fun T : Finset I => ∑ i ∈ T, d i
    ∀ (enough : targets.Nonempty),
      let L := targets.inf' enough cost
      (∀ B, (∃ S ⊆ all, S.card=B ∧ passes A d P k S) ↔ max P L ≤ B ∧ B ≤ all.card) ∧
        ∀ T ∈ targets,∀ B, max P (cost T) ≤ B → B ≤ all.card →
          ∃ S ⊆ all, S.card=B ∧ passes A d P k S ∧ ∀ i ∈ T, d i ≤ (S ∩ A i).card := by
  classical
  intro all can targets cost enough L
  have make T (tt : T ∈ targets) B (lower : max P (cost T) ≤ B) (upper : B ≤ all.card) :
      ∃ S ⊆ all, S.card=B ∧ passes A d P k S ∧ ∀ i ∈ T, d i ≤ (S ∩ A i).card := by
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp tt
    have each i (hi : i ∈ T) := exists_subset_card_eq (mem_filter.mp (sub hi)).2
    let part := fun i => if hi : i ∈ T then (each i hi).choose else ∅
    have spec i (hi : i ∈ T) : part i ⊆ A i ∧ (part i).card=d i := by
      dsimp [part]; rw [dite_eq_left hi]; exact (each i hi).choose_spec
    let U := T.biUnion part
    have count : U.card=cost T := by
      rw [show U.card=∑ i ∈ T, (part i).card from card_biUnion (fun i hi j hj ne =>
        (disjoint i j ne).mono (spec i hi).1 (spec j hj).1)]
      exact sum_congr rfl (fun i hi => (spec i hi).2)
    have inside : U ⊆ all := by
      intro x hx; obtain ⟨i, it, mem⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i, mem_univ _, (spec i it).1 mem⟩
    obtain ⟨S, us, sa, bill⟩ := exists_subsuperset_card_eq
      inside (count ▸ (le_max_right ..).trans lower) upper
    have won i (hi : i ∈ T) : d i ≤ (S ∩ A i).card := by
      rw [← (spec i hi).2]; apply card_le_card; intro x h
      exact mem_inter.mpr ⟨us (mem_biUnion.mpr ⟨i, hi, h⟩), (spec i hi).1 h⟩
    have st : T ⊆ univ.filter fun i => d i ≤ (S ∩ A i).card := fun i hi =>
      mem_filter.mpr ⟨mem_univ i, won i hi⟩
    exact ⟨S, sa, bill,⟨bill ▸ (le_max_left ..).trans lower, sz ▸ card_le_card st⟩, won⟩
  refine ⟨?_, make⟩; intro B; constructor
  · rintro ⟨S, sa, rfl, pop, seats⟩; obtain ⟨T, sub, sz⟩ := exists_subset_card_eq seats
    have secured i (hi : i ∈ T) := (mem_filter.mp (sub hi)).2
    have eligible : T ⊆ can := fun i hi => mem_filter.mpr ⟨mem_univ i,
      (secured i hi).trans (card_le_card inter_subset_right)⟩
    have cap := sum_le_sum (fun i hi => secured i hi)
    have union : T.biUnion (fun i => S ∩ A i) ⊆ S := by
      intro x hx; obtain ⟨i, _, v⟩ := mem_biUnion.mp hx; exact (mem_inter.mp v).1
    have ck := card_le_card union; rw [card_biUnion (fun i _ j _ ne =>
      (disjoint i j ne).mono inter_subset_right inter_subset_right)] at ck
    have lc : L ≤ cost T := inf'_le cost (mem_powersetCard.mpr ⟨eligible, sz⟩)
    exact ⟨max_le pop (lc.trans (cap.trans ck)), card_le_card sa⟩
  · rintro ⟨low, high⟩; obtain ⟨T, mem, e⟩ := exists_mem_eq_inf' (s := targets) enough cost
    change L=cost T at e; rw [e] at low; obtain ⟨S, sa, sz, ok, _⟩ := make T mem B low high
    exact ⟨S, sa, sz, ok⟩

end MathlibExt.GameTheory.DoubleMajoritySwitch
