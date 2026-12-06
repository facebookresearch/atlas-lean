/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.ParityRecords
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SuccPred.Nat
import Mathlib.Data.Fin.VecNotation

namespace Cslib.Games.ParityGame

private def complete {n : ℕ} (priority : Fin n → ℕ) : ParityGame (Fin n) where
  owner _ := .even
  Move _ _ := True
  priority := priority
  serial v := ⟨v, trivial⟩

private def endpoints : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨2 * i.val, by omega⟩) (by
    intro i j hij
    change 2 * i.val < 2 * j.val
    omega)

-- Both chosen endpoints are odd. An even maximum in the skipped position still counts.
example : (complete ![1, 4, 3]).IsISequence .even 1 id endpoints := by
  rw [isISequence_iff_interval_sup]
  exact ⟨by decide, fun _ _ _ ↦ trivial, by decide⟩

-- The skipped position also defeats Eve when it exceeds both even endpoints and is odd.
example : ¬ (complete ![2, 5, 4]).IsISequence .even 1 id endpoints := by
  rw [isISequence_iff_interval_sup]
  intro h
  have hpair := h.2.2 (0 : Fin 2) 1 rfl
  revert hpair
  decide

example : (complete ![2, 5, 4]).IsISequence .odd 1 id endpoints := by
  rw [isISequence_iff_interval_sup]
  exact ⟨by decide, fun _ _ _ ↦ trivial, by decide⟩

-- An odd maximum at the final chosen time defeats Eve even if the interior is even.
example : ¬ (complete ![2, 4, 5]).IsISequence .even 1 id endpoints := by
  rw [isISequence_iff_interval_sup]
  intro h
  have hpair := h.2.2 (0 : Fin 2) 1 rfl
  revert hpair
  decide

private def stayOnly : ParityGame (Fin 3) where
  owner _ := .even
  Move := Eq
  priority _ := 2
  serial v := ⟨v, rfl⟩

-- The selected interval has even maximum 2, but the step to the skipped position is illegal.
example : ¬ stayOnly.IsISequence .even 1 id endpoints := by
  rw [isISequence_iff_interval_sup]
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h.2.1 0 1 (by simp [Fin.covBy_iff]))

-- Even a legal play with an even maximum of zero is outside the positive-priority model.
example : ¬ (complete ![0, 0, 0]).IsISequence .even 1 id endpoints := by
  rw [isISequence_iff_interval_sup]
  intro h
  exact (by decide : ¬ 0 < (0 : ℕ)) (h.1 0)

private def oneVisit : Fin 1 ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val (fun _ _ h ↦ h)

-- A single visit to an odd priority is a 0-sequence even for Eve, since there is no pair.
example : (complete ![1]).IsISequence .even 0 (fun _ : ℕ ↦ 0) oneVisit := by
  rw [isISequence_iff_interval_sup]
  exact ⟨by decide, fun _ _ _ ↦ trivial, by decide⟩

-- The 0-sequence condition is vacuous for intervals only, not for legality of the play.
example : ¬ stayOnly.IsISequence .even 0 (fun t : ℕ ↦ if t = 0 then 0 else 1) oneVisit := by
  rw [isISequence_iff_interval_sup]
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h.2.1 0 1 (by simp))

private theorem top_eq_three (n : ℕ) (hn : n = 2 ∨ n = 3) : recordTop (V := Fin n) = 3 := by
  rw [recordTop_eq_iff, Fintype.card_fin]
  constructor
  · omega
  · intro j hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl <;> omega

example : recordTop (V := Fin 0) = 0 := by
  rw [recordTop_eq_iff, Fintype.card_fin]
  simp

-- Transfer a hand-checked finite table to the actual record slots. `decide` in the tests below
-- enumerates only concrete indices and priorities in the table, never a record update.
private theorem checkedUpdate {V : Type*} [Fintype V] {G : ParityGame V} {m : ℕ}
    (hm : recordTop (V := V) + 1 = m) (r : G.WinRecord) (p : Player) (v : V)
    (hv : 0 < G.priority v) (old new : Fin m → ℕ)
    (hr : ∀ j, r.entry (j.cast hm.symm) = old j)
    (table : ∃ s : Finset (Fin m),
      (∀ i, i ∈ s ↔
        ((old i = 0 ∨ old i % 2 ≠ (if p = .even then 0 else 1)) ∧
          G.priority v % 2 = (if p = .even then 0 else 1) ∧
          (∀ j < i, 0 < old j ∧ old j % 2 = (if p = .even then 0 else 1))) ∨
          (0 < old i ∧ old i < G.priority v)) ∧
      ∀ j, (match s.max with
        | none => old j
        | some i => if j < i then 0 else if j = i then G.priority v else old j) = new j) :
    ∀ j, (r.update p v hv).entry (j.cast hm.symm) = new j := by
  subst m
  simp only [Fin.cast_refl, id_eq] at hr ⊢
  obtain ⟨s, hs, hnew⟩ := table
  intro j
  rw [r.update_entry_of_eligible p v hv s]
  · have hj := hnew j
    cases hmax : s.max <;> simp only [hmax, hr] at hj ⊢ <;> exact hj
  · intro i
    simpa only [hr] using hs i

private def two : ParityGame (Fin 2) := complete ![3, 2]
private theorem twoSlots : recordTop (V := Fin 2) + 1 = 4 := by rw [top_eq_three 2 (by decide)]

private def startTwo : two.WinRecord := WinRecord.initial.update .even 0 (by decide)

private theorem startTwo_empty (j : Fin 4) : startTwo.entry (j.cast twoSlots.symm) = 0 :=
  checkedUpdate twoSlots (WinRecord.initial : two.WinRecord) .even 0 (by decide)
    (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ (WinRecord.eq_initial_iff _).mp rfl _) ⟨∅, by decide, by decide⟩ j

private def afterTwos : ℕ → two.WinRecord
  | 0 => startTwo
  | n + 1 => (afterTwos n).update .even 1 (by decide)

private theorem first (j : Fin 4) : (afterTwos 1).entry (j.cast twoSlots.symm) = ![2, 0, 0, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) (fun _ ↦ 0) ![2, 0, 0, 0]
    startTwo_empty ⟨{0}, by decide, by decide⟩ j

private theorem second (j : Fin 4) : (afterTwos 2).entry (j.cast twoSlots.symm) = ![0, 2, 0, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![2, 0, 0, 0] ![0, 2, 0, 0]
    first ⟨{1}, by decide, by decide⟩ j

private theorem third (j : Fin 4) : (afterTwos 3).entry (j.cast twoSlots.symm) = ![2, 2, 0, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![0, 2, 0, 0] ![2, 2, 0, 0]
    second ⟨{0}, by decide, by decide⟩ j

private theorem fourth (j : Fin 4) : (afterTwos 4).entry (j.cast twoSlots.symm) = ![0, 0, 2, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![2, 2, 0, 0] ![0, 0, 2, 0]
    third ⟨{2}, by decide, by decide⟩ j

private theorem fifth (j : Fin 4) : (afterTwos 5).entry (j.cast twoSlots.symm) = ![2, 0, 2, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![0, 0, 2, 0] ![2, 0, 2, 0]
    fourth ⟨{0}, by decide, by decide⟩ j

private theorem sixth (j : Fin 4) : (afterTwos 6).entry (j.cast twoSlots.symm) = ![0, 2, 2, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![2, 0, 2, 0] ![0, 2, 2, 0]
    fifth ⟨{1}, by decide, by decide⟩ j

private theorem seventh (j : Fin 4) : (afterTwos 7).entry (j.cast twoSlots.symm) = ![2, 2, 2, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![0, 2, 2, 0] ![2, 2, 2, 0]
    sixth ⟨{0}, by decide, by decide⟩ j

private theorem eighth (j : Fin 4) : (afterTwos 8).entry (j.cast twoSlots.symm) = ![0, 0, 0, 2] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![2, 2, 2, 0] ![0, 0, 0, 2]
    seventh ⟨{3}, by decide, by decide⟩ j

private theorem topCast : (3 : Fin 4).cast twoSlots.symm = Fin.last (recordTop (V := Fin 2)) :=
  Fin.ext (top_eq_three 2 (by decide)).symm

example : ¬ (afterTwos 7).DeclaredWin := by
  change ¬ ((afterTwos 6).update .even 1 (by decide)).DeclaredWin
  rw [WinRecord.declaredWin_update_iff]
  rintro (ht | ⟨_, hlower⟩)
  · rw [← topCast, sixth] at ht
    exact ht rfl
  · have hm : (0 : Fin 4).cast twoSlots.symm < Fin.last (recordTop (V := Fin 2)) := by
      rw [← topCast]
      exact (by decide : (0 : ℕ) < 3)
    have h := (hlower _ hm).1
    rw [sixth] at h
    exact (by decide : ¬ 0 < (0 : ℕ)) h

example : (afterTwos 8).DeclaredWin := by
  change ((afterTwos 7).update .even 1 (by decide)).DeclaredWin
  rw [WinRecord.declaredWin_update_iff]
  right
  refine ⟨by decide, fun j hj ↦ ?_⟩
  let k := j.cast twoSlots
  have hk : k < 3 := by
    rw [← topCast] at hj
    exact hj
  have hentry : (afterTwos 7).entry j = ![2, 2, 2, 0] k := by
    have he : k.cast twoSlots.symm = j := Fin.ext rfl
    simpa only [he] using seventh k
  have htable : ∀ k : Fin 4, k < 3 → 0 < ![2, 2, 2, 0] k ∧ ![2, 2, 2, 0] k % 2 = 0 :=
    by decide
  rw [hentry]
  exact htable k hk

-- A subsequent move need not satisfy rule (a) for an already declared win to persist.
example : ((afterTwos 8).update .even 0 (by decide)).DeclaredWin := by
  rw [WinRecord.declaredWin_update_iff]
  left
  rw [← topCast, eighth]
  decide

-- A higher odd arrival can overwrite several smaller positive slots. The greatest eligible
-- index wins (slot 1), slot 0 is cleared, and later the smaller even 2 replaces the odd 3.
private def oddArrival : two.WinRecord := (afterTwos 3).update .even 0 (by decide)

private theorem oddArrival_entries (j : Fin 4) :
    oddArrival.entry (j.cast twoSlots.symm) = ![0, 3, 0, 0] j :=
  checkedUpdate twoSlots _ .even 0 (by decide) ![2, 2, 0, 0] ![0, 3, 0, 0]
    third ⟨{0, 1}, by decide, by decide⟩ j

private theorem afterOddOne (j : Fin 4) :
    (oddArrival.update .even 1 (by decide)).entry (j.cast twoSlots.symm) = ![2, 3, 0, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![0, 3, 0, 0] ![2, 3, 0, 0]
    oddArrival_entries ⟨{0}, by decide, by decide⟩ j

example (j : Fin 4) :
    ((oddArrival.update .even 1 (by decide)).update .even 1 (by decide)).entry
      (j.cast twoSlots.symm) = ![0, 2, 0, 0] j :=
  checkedUpdate twoSlots _ .even 1 (by decide) ![2, 3, 0, 0] ![0, 2, 0, 0]
    afterOddOne ⟨{1}, by decide, by decide⟩ j

-- Adam puts the very first 3 into slot 0 instead of ignoring it.
example (j : Fin 4) :
    ((WinRecord.initial : two.WinRecord).update .odd 0 (by decide)).entry
      (j.cast twoSlots.symm) = ![3, 0, 0, 0] j :=
  checkedUpdate twoSlots _ .odd 0 (by decide) (fun _ ↦ 0) ![3, 0, 0, 0]
    (fun _ ↦ (WinRecord.eq_initial_iff _).mp rfl _) ⟨{0}, by decide, by decide⟩ j

private def three : ParityGame (Fin 3) := complete ![1, 2, 1]
private theorem threeSlots : recordTop (V := Fin 3) + 1 = 4 := by rw [top_eq_three 3 (by decide)]

-- The losing play 1, 2, 1, 1, ... through three positions fills only slot 0.
private def firstOne : three.WinRecord := WinRecord.initial.update .even 0 (by decide)

private theorem firstOne_empty (j : Fin 4) : firstOne.entry (j.cast threeSlots.symm) = 0 :=
  checkedUpdate threeSlots (WinRecord.initial : three.WinRecord) .even 0 (by decide)
    (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ (WinRecord.eq_initial_iff _).mp rfl _) ⟨∅, by decide, by decide⟩ j

private def afterOnes : ℕ → three.WinRecord
  | 0 => firstOne.update .even 1 (by decide)
  | n + 1 => (afterOnes n).update .even 2 (by decide)

example (n : ℕ) (j : Fin 4) :
    (afterOnes n).entry (j.cast threeSlots.symm) = ![2, 0, 0, 0] j := by
  induction n generalizing j with
  | zero =>
    exact checkedUpdate threeSlots firstOne .even 1 (by decide) (fun _ ↦ 0) ![2, 0, 0, 0]
      firstOne_empty ⟨{0}, by decide, by decide⟩ j
  | succ n ih =>
    exact checkedUpdate threeSlots (afterOnes n) .even 2 (by decide) ![2, 0, 0, 0] ![2, 0, 0, 0]
      ih ⟨∅, by decide, by decide⟩ j

end Cslib.Games.ParityGame
