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

/-- The alternating pairing of an even number of apex wires. The unshifted pairing uses
`(0, 1), (2, 3), …`, and the shifted pairing joins each odd index to its cyclic successor. -/
def apexMate {n : ℕ} (shift : Bool) (i : Fin (2 * n)) : Fin (2 * n) :=
  alternatingCyclicMate shift i

/-- Applying either alternating pairing twice recovers the original slot. -/
theorem apexMate_involutive (n : ℕ) (shift : Bool) :
    Function.Involutive (@apexMate n shift) :=
  alternatingCyclicMate_involutive ⟨n, two_mul n⟩ shift

/-- Neither alternating pairing ever pairs a slot with itself. -/
theorem apexMate_ne_self {n : ℕ} (shift : Bool) (i : Fin (2 * n)) : apexMate shift i ≠ i := by
  have hn : 2 ≤ 2 * n := by have := i.isLt; omega
  exact alternatingCyclicMate_ne_self hn shift i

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
    cases h : evenCyclicSlot i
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
