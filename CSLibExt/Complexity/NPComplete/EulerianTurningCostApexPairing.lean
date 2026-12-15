/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingTrace
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRouting

/-!
# Joining disjoint paths into one circuit at the apex

Two alternating pairings of an even cyclic list together connect every consecutive pair of
positions. Conjugating these pairings lets us join the endpoint pairing of any collection of
paths to form one component. These statements concern the chosen turns, not a search for a tour.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph

/-- Whether a slot in the even cyclic order has an even index. -/
def apexEvenSlot {n : ℕ} (i : Fin (2 * n)) : Bool := i.val % 2 == 0

private theorem apexEvenSlot_next {n : ℕ} (i : Fin (2 * n)) :
    apexEvenSlot (junctionRingNext i) = !apexEvenSlot i :=
  congrArg (fun p : Fin n × Bool => p.2) (junctionRingPort_next i)

private theorem apexEvenSlot_prev {n : ℕ} (i : Fin (2 * n)) :
    apexEvenSlot (junctionRingPrev i) = !apexEvenSlot i :=
  congrArg (fun p : Fin n × Bool => p.2) (junctionRingPort_prev i)

/-- The two alternating pairings of an even cyclic order. The unshifted pairing uses the pairs
`(0, 1), (2, 3), …`, and the shifted pairing joins each odd index to its cyclic successor. -/
def apexMate {n : ℕ} (shift : Bool) (i : Fin (2 * n)) : Fin (2 * n) :=
  if apexEvenSlot i = !shift then junctionRingNext i else junctionRingPrev i

/-- Applying either alternating pairing twice recovers the original slot. -/
theorem apexMate_involutive (n : ℕ) (shift : Bool) :
    Function.Involutive (@apexMate n shift) := by
  intro i
  unfold apexMate
  by_cases hi : apexEvenSlot i = !shift
  · rw [ite_eq_left hi]
    have hn : apexEvenSlot (junctionRingNext i) ≠ !shift := by
      rw [apexEvenSlot_next, hi, Bool.not_not]
      cases shift <;> decide
    rw [ite_eq_right hn, junctionRingPrev_next]
  · rw [ite_eq_right hi]
    have h := apexEvenSlot_prev i
    have he : apexEvenSlot i = shift := by
      cases shift <;> cases h' : apexEvenSlot i <;> simp_all
    rw [he] at h
    rw [ite_eq_left h, junctionRingNext_prev]

/-- Neither alternating pairing ever pairs a slot with itself. -/
theorem apexMate_ne_self {n : ℕ} (shift : Bool) (i : Fin (2 * n)) : apexMate shift i ≠ i := by
  have hn : 2 ≤ 2 * n := by have := i.isLt; omega
  unfold apexMate
  split
  · exact junctionRingNext_ne_self hn i
  · intro h
    exact junctionRingNext_ne_self hn i ((congrArg junctionRingNext h).symm.trans
      (junctionRingNext_prev i))

/-- A graph joins the mates of each of two fixed-point-free involutions. -/
def twoPairGraph {A : Type*} (a b : A → A)
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hna : ∀ i, a i ≠ i) (hnb : ∀ i, b i ≠ i) : SimpleGraph A where
  Adj i j := a i = j ∨ b i = j
  symm := ⟨by
    rintro i j (rfl | rfl)
    · exact Or.inl (ha i)
    · exact Or.inr (hb i)⟩
  loopless := ⟨fun i h => h.elim (hna i) (hnb i)⟩

/-- The two alternating pairings of a nonempty even order connect the whole order. -/
theorem apexMate_twoPairGraph_connected {n : ℕ} (hn : 0 < n) :
    (twoPairGraph (apexMate (n := n) false) (apexMate true)
      (apexMate_involutive n false) (apexMate_involutive n true)
      (apexMate_ne_self false) (apexMate_ne_self true)).Connected := by
  let G := twoPairGraph (apexMate (n := n) false) (apexMate true)
    (apexMate_involutive n false) (apexMate_involutive n true)
    (apexMate_ne_self false) (apexMate_ne_self true)
  let z : Fin (2 * n) := ⟨0, by omega⟩
  have hstep (i : Fin (2 * n)) : G.Adj i (junctionRingNext i) := by
    change apexMate false i = junctionRingNext i ∨ apexMate true i = junctionRingNext i
    cases h : apexEvenSlot i
    · right
      exact ite_eq_left h
    · left
      exact ite_eq_left h
  have hpath (k : ℕ) (hk : k < 2 * n) : G.Reachable z ⟨k, hk⟩ := by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      let i : Fin (2 * n) := ⟨k, by omega⟩
      have hnext : junctionRingNext i = ⟨k + 1, hk⟩ :=
        Fin.ext (by exact ite_eq_left hk)
      exact (ih (by omega)).trans (hnext ▸ (hstep i).reachable)
  exact (connected_iff_exists_forall_reachable G).mpr ⟨z, fun i => hpath i.val i.isLt⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
