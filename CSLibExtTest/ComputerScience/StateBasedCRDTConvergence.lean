/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.StateBasedCRDTConvergence
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert

/-!
# Tests for payload convergence of state-based CRDT histories

A two-replica grow-only-set history over `Bool` replicas with `ℕ` update-occurrence IDs and
`Finset ℕ` payloads. Replica `true` inserts element `5` at step `0`; replica `false` merges
that snapshot at step `2`; every other step is a no-op. Applying
`Cslib.Distributed.Replication.stateBased_strongEventualConsistency` yields the
least-upper-bound characterization of each snapshot payload, equal payloads at ticks `1` and
`3` from equal delivered sets, and strong eventual consistency under payload equality. The
instance is non-degenerate: snapshots with different delivered sets have different payloads.
-/

namespace CSLibExtTest.ComputerScience.StateBasedCRDTConvergence

open Cslib.Distributed Cslib.Distributed.Replication

/-- The grow-only-set object: queries observe the payload, updates insert, merges join. -/
private def gset : StateBasedReplicatedObject (Finset ℕ) Unit (fun _ => Finset ℕ) ℕ where
  initial := ∅
  query := fun _ s => (s, s)
  update := fun a s => insert a s
  merge := fun s t => s ⊔ t

private theorem gset_monotonic : gset.IsMonotonicSemilattice := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    rfl
  · intro a s
    exact Finset.subset_insert a s
  · intro q s q'
    rfl

/-- The single update occurrence `0` originates at replica `true`, step `0`. -/
private def eventOrigin : ℕ → Bool × ℕ := fun u => if u = 0 then (true, 0) else (false, 0)

/-- Occurrence `0` inserts element `5`. -/
private def eventMethod : ℕ → ℕ := fun u => if u = 0 then 5 else 0

/-- Every occurrence observes the empty pre-state. -/
private def eventPreState : ℕ → Finset ℕ := fun _ => ∅

/-- Snapshot payloads: `true` gains `{5}` after step `0`; `false` gains it after step `2`. -/
private def testStates : Cslib.ωSequence (Bool → Finset ℕ) := fun t r =>
  if r = true then (if t = 0 then (∅ : Finset ℕ) else {5}) else
    (if 3 ≤ t then ({5} : Finset ℕ) else ∅)

/-- Deliveries: occurrence `0` at `(true, 0)` and, via the merge, at `(false, 2)`. -/
private def testDeliveries : Cslib.ωSequence (Bool → Finset ℕ) := fun t r =>
  if r = true ∧ t = 0 then ({0} : Finset ℕ) else
    if r = false ∧ t = 2 then {0} else ∅

private def testHistory : History Bool ℕ (Finset ℕ) where
  correct := fun _ => True
  states := testStates
  deliveries := testDeliveries
  started := fun _ _ => False
  completion := fun _ _ => none
  completion_valid := by
    intro r t u h
    simp at h

private theorem states_eq (t : ℕ) (r : Bool) : testHistory.states t r
    = (if r = true then (if t = 0 then (∅ : Finset ℕ) else {5}) else
      (if 3 ≤ t then ({5} : Finset ℕ) else ∅)) := rfl

private theorem deliveries_eq (t : ℕ) (r : Bool) : testHistory.deliveries t r
    = (if r = true ∧ t = 0 then ({0} : Finset ℕ) else
      if r = false ∧ t = 2 then {0} else ∅) := rfl

private theorem st_true_of_ne (t : ℕ) (h : t ≠ 0) :
    testHistory.states t true = ({5} : Finset ℕ) := by
  rw [states_eq, ite_eq_left rfl, ite_eq_right h]

private theorem st_false_of_le (t : ℕ) (h : 3 ≤ t) :
    testHistory.states t false = ({5} : Finset ℕ) := by
  rw [states_eq, ite_eq_right (by decide : ¬(false : Bool) = true), ite_eq_left h]

private theorem dl_true_of_ne (t : ℕ) (h : t ≠ 0) :
    testHistory.deliveries t true = (∅ : Finset ℕ) := by
  rw [deliveries_eq, ite_eq_right (by rintro ⟨-, h0⟩; exact h h0),
    ite_eq_right (by rintro ⟨hf, -⟩; exact absurd hf (by decide))]

private theorem dl_false_of_ne2 (t : ℕ) (h : t ≠ 2) :
    testHistory.deliveries t false = (∅ : Finset ℕ) := by
  rw [deliveries_eq, ite_eq_right (by rintro ⟨hf, -⟩; exact absurd hf (by decide)),
    ite_eq_right (by rintro ⟨-, h2⟩; exact h h2)]

private theorem dl0T : testHistory.deliveries 0 true = ({0} : Finset ℕ) := by decide

private theorem dl2F : testHistory.deliveries 2 false = ({0} : Finset ℕ) := by decide

private theorem dl0F : testHistory.deliveries 0 false = (∅ : Finset ℕ) := by decide

private theorem dl1F : testHistory.deliveries 1 false = (∅ : Finset ℕ) := by decide

private theorem delivered_zero (j : Bool) : testHistory.delivered j 0 = (∅ : Set ℕ) := by
  ext u
  simp only [History.delivered]
  constructor
  · rintro ⟨k, hk, -⟩
    exact absurd hk (Nat.not_lt_zero k)
  · intro h
    exact False.elim h

private theorem delivered_true_1 : testHistory.delivered true 1 = ({0} : Set ℕ) := by
  ext u
  simp only [History.delivered]
  constructor
  · rintro ⟨k, hkt, hku⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [dl0T, Finset.mem_singleton] at hku
    subst hku
    exact Set.mem_singleton 0
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    exact ⟨0, by decide, by decide⟩

private theorem delivered_false_3 : testHistory.delivered false 3 = ({0} : Set ℕ) := by
  ext u
  simp only [History.delivered]
  constructor
  · rintro ⟨k, hkt, hku⟩
    have h3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · rw [dl0F] at hku
      exact absurd hku (Finset.notMem_empty u)
    · rw [dl1F] at hku
      exact absurd hku (Finset.notMem_empty u)
    · rw [dl2F, Finset.mem_singleton] at hku
      subst hku
      exact Set.mem_singleton 0
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    exact ⟨2, by decide, by decide⟩

private theorem hInitial : ∀ r, testHistory.states 0 r = gset.initial := by
  intro r
  cases r with
  | true => decide
  | false => decide

private theorem hSteps : ∀ r t, (testHistory.states (t + 1) r = testHistory.states t r ∧
      (↑(testHistory.deliveries t r) : Set ℕ) = ∅) ∨
      (∃ u, eventOrigin u = (r, t) ∧ (∀ j, u ∉ testHistory.delivered j t) ∧
        eventPreState u = testHistory.states t r ∧
        testHistory.states (t + 1) r = gset.update (eventMethod u) (testHistory.states t r) ∧
        (↑(testHistory.deliveries t r) : Set ℕ) = {u}) ∨
      (∃ j t', t' < t ∧ testHistory.states (t + 1) r
        = gset.merge (testHistory.states t r) (testHistory.states t' j) ∧
        (↑(testHistory.deliveries t r) : Set ℕ) = testHistory.delivered j t') := by
  intro r t
  cases r with
  | true =>
      cases t with
      | zero =>
          right; left
          refine ⟨0, by decide, ?_, by decide, by decide, ?_⟩
          · intro j h
            rw [delivered_zero j] at h
            exact h
          · exact Finset.coe_singleton 0
      | succ k =>
          left
          refine ⟨?_, ?_⟩
          · rw [st_true_of_ne (k + 1 + 1) (by omega), st_true_of_ne (k + 1) (by omega)]
          · have h : testHistory.deliveries (k + 1) true = (∅ : Finset ℕ) :=
              dl_true_of_ne (k + 1) (by omega)
            rw [h, Finset.coe_empty]
  | false =>
      cases t with
      | zero =>
          left
          refine ⟨by decide, ?_⟩
          · exact Finset.coe_empty
      | succ k =>
          cases k with
          | zero =>
              left
              refine ⟨by decide, ?_⟩
              · exact Finset.coe_empty
          | succ k' =>
              cases k' with
              | zero =>
                  right; right
                  refine ⟨true, 1, by decide, by decide, ?_⟩
                  · rw [delivered_true_1]
                    exact Finset.coe_singleton 0
              | succ k'' =>
                  left
                  refine ⟨?_, ?_⟩
                  · rw [st_false_of_le (k'' + 1 + 1 + 1 + 1) (by omega),
                      st_false_of_le (k'' + 1 + 1 + 1) (by omega)]
                  · have h : testHistory.deliveries (k'' + 1 + 1 + 1) false
                        = (∅ : Finset ℕ) :=
                        dl_false_of_ne2 (k'' + 1 + 1 + 1) (by omega)
                    rw [h, Finset.coe_empty]

private theorem hDelivery : EventualDelivery testHistory := by
  intro i j _ _ t u hu
  simp only [History.delivered] at hu
  obtain ⟨k, hkt, hku⟩ := hu
  have hsub : testHistory.deliveries k i ⊆ ({0} : Finset ℕ) := by
    intro v hv
    rw [deliveries_eq] at hv
    by_cases h1 : i = true ∧ k = 0
    · rw [ite_eq_left h1] at hv
      exact hv
    · rw [ite_eq_right h1] at hv
      by_cases h2 : i = false ∧ k = 2
      · rw [ite_eq_left h2] at hv
        exact hv
      · rw [ite_eq_right h2] at hv
        exact absurd hv (Finset.notMem_empty v)
  have hu0 : u = 0 := Finset.mem_singleton.mp (hsub hku)
  subst hu0
  refine ⟨t + 3, by omega, ?_⟩
  simp only [History.delivered]
  cases j with
  | true => exact ⟨0, by omega, by decide⟩
  | false => exact ⟨2, by omega, by decide⟩

private theorem hTermination : Termination testHistory := by
  intro r t h
  exact False.elim h

private theorem testConsequence : (∀ r t, IsLUB (insert gset.initial
      ((fun u => gset.update (eventMethod u) (eventPreState u)) '' testHistory.delivered r t))
      (testHistory.states t r)) ∧
    (∀ i j t t', testHistory.delivered i t = testHistory.delivered j t' →
      testHistory.states t i = testHistory.states t' j) ∧
    StrongEventualConsistency testHistory ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩ :=
  stateBased_strongEventualConsistency gset testHistory eventOrigin eventMethod eventPreState
    gset_monotonic hInitial hSteps hDelivery hTermination

example : testHistory.states 1 true = testHistory.states 3 false :=
  testConsequence.2.1 true false 1 3 (by rw [delivered_true_1, delivered_false_3])

example : IsLUB ({∅, ({5} : Finset ℕ)} : Set (Finset ℕ)) ({5} : Finset ℕ) := by
  have h := testConsequence.1 true 1
  rw [delivered_true_1] at h
  have hf0 : gset.update (eventMethod 0) (eventPreState 0) = ({5} : Finset ℕ) := by decide
  rw [Set.image_singleton, hf0] at h
  have hst : testHistory.states 1 true = ({5} : Finset ℕ) := by decide
  rw [hst] at h
  exact h

example : StrongEventualConsistency testHistory ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩ :=
  testConsequence.2.2

example : testHistory.states 0 true ≠ testHistory.states 1 true := by decide

example : testHistory.states 2 false ≠ testHistory.states 3 false := by decide

example : testHistory.delivered true 0 ≠ testHistory.delivered true 1 := by
  rw [delivered_zero true, delivered_true_1]
  intro h
  have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) := h.symm ▸ Set.mem_singleton 0
  exact h0

end CSLibExtTest.ComputerScience.StateBasedCRDTConvergence
