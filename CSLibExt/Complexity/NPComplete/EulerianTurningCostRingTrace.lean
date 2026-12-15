/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRing
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Following turns in a uniformly set variable ring

Each join of the ring has three parallel rails. In a uniform junction state, these three rails
and the two terminals facing that join form one path. Label each edge by its join: the label is
constant along every selected local turn, and every edge can reach the right terminal of its
join. This records both the routing and the absence of an internal closed component.

## References

[Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with turning costs*
(§5.2, proof of Theorem 4, Figure 8)][ellisMonaghan2013turningCosts].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph

/-- The join to which an edge belongs in a uniform state. A right-facing terminal belongs to
the following join and a left-facing terminal to the preceding join. -/
def junctionSegment {n : ℕ} (state : Bool) : JunctionRingEdge n → Fin n
  | .inl (i, _) => i
  | .inr (i, b) => if b = !state then i else junctionRingPrev i

/-- A chosen turn in a uniform state connects edges of the same join. -/
theorem junctionSegment_port_mate {n : ℕ} (state : Bool) (i : Fin n) (p : Fin 8) :
    junctionSegment state (junctionRingPortEdge i p) =
      junctionSegment state (junctionRingPortEdge i (junctionMate state p)) := by
  cases state <;> fin_cases p <;> rfl

/-- The right-facing terminal belongs to the join starting at its junction. -/
@[simp]
theorem junctionSegment_right_terminal {n : ℕ} (state : Bool) (i : Fin n) :
    junctionSegment state (.inr (i, !state)) = i :=
  ite_eq_left rfl

private theorem portEdge_facing_terminal {n : ℕ} (state right : Bool) (i : Fin n) :
    junctionRingPortEdge i (junctionTerminal state right) = .inr (i, state != right) := by
  cases state <;> cases right <;> rfl

/-- The graph on edges of the open ring in which an adjacency is a chosen local turn. -/
def junctionSegmentGraph (n : ℕ) (state : Bool) : SimpleGraph (JunctionRingEdge n) where
  Adj e f := e ≠ f ∧ ∃ (i : Fin n) (p : Fin 8),
    e = junctionRingPortEdge i p ∧ f = junctionRingPortEdge i (junctionMate state p)
  symm := ⟨by
    rintro e f ⟨hne, i, p, rfl, rfl⟩
    exact ⟨hne.symm, i, junctionMate state p, rfl,
      by rw [(junctionMate_involutive_adjacent state).1 p]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem junctionSegmentGraph_turn {n : ℕ} (state : Bool) (i : Fin n) (p : Fin 8) :
    (junctionSegmentGraph n state).Reachable (junctionRingPortEdge i p)
      (junctionRingPortEdge i (junctionMate state p)) := by
  by_cases h : junctionRingPortEdge i p = junctionRingPortEdge i (junctionMate state p)
  · rw [h]
  · exact (show (junctionSegmentGraph n state).Adj _ _ from ⟨h, i, p, rfl, rfl⟩).reachable

private theorem three_coverage : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∀ r, r = a ∨ r = b ∨ r = c := by decide

private theorem junctionSegmentGraph_at_join {n : ℕ} (state : Bool) (i : Fin n) :
    let G := junctionSegmentGraph n state
    let root : JunctionRingEdge n := .inr (i, !state)
    (∀ r : Fin 3, G.Reachable (.inl (i, r)) root) ∧
      G.Reachable (.inr (junctionRingNext i, state)) root := by
  dsimp only
  let G := junctionSegmentGraph n state
  let next := junctionRingNext i
  let root : JunctionRingEdge n := .inr (i, !state)
  obtain ⟨a, b, c, hab, hac, hbc, h₁, h₂, h₃, h₄⟩ := exists_junction_rail_path state
  have har : G.Reachable (.inl (i, a)) root := by
    have h := junctionSegmentGraph_turn state i (junctionRail true a)
    rw [h₁, junctionRingPortEdge_right, portEdge_facing_terminal] at h
    cases state <;> exact h
  have hab' : G.Reachable (.inl (i, a)) (.inl (i, b)) := by
    have h := junctionSegmentGraph_turn state next (junctionRail false a.rev)
    rw [h₂] at h
    simpa only [next, junctionRingPortEdge_left, Fin.rev_rev, junctionRingPrev_next] using h
  have hbc' : G.Reachable (.inl (i, b)) (.inl (i, c)) := by
    have h := junctionSegmentGraph_turn state i (junctionRail true b)
    rw [h₃, junctionRingPortEdge_right, junctionRingPortEdge_right] at h
    exact h
  have hct : G.Reachable (.inl (i, c)) (.inr (next, state)) := by
    have h := junctionSegmentGraph_turn state next (junctionRail false c.rev)
    rw [h₄, junctionRingPortEdge_left, Fin.rev_rev, portEdge_facing_terminal] at h
    have hb : (state != false) = state := by cases state <;> rfl
    simpa only [next, junctionRingPrev_next, hb] using h
  have hbr := hab'.symm.trans har
  have hcr := hbc'.symm.trans hbr
  refine ⟨fun r => ?_, hct.symm.trans hcr⟩
  rcases three_coverage a b c hab hac hbc r with rfl | rfl | rfl
  · exact har
  · exact hbr
  · exact hcr

/-- Two edges of the uniformly set open ring are connected through chosen turns exactly when
they have the same join label. In particular, each component has its two facing terminals. -/
theorem junctionSegmentGraph_reachable_iff {n : ℕ} (state : Bool) (e f : JunctionRingEdge n) :
    (junctionSegmentGraph n state).Reachable e f ↔
      junctionSegment state e = junctionSegment state f := by
  let G := junctionSegmentGraph n state
  have root_reachable (e : JunctionRingEdge n) :
      G.Reachable e (.inr (junctionSegment state e, !state)) := by
    rcases e with ⟨i, r⟩ | ⟨i, b⟩
    · exact (junctionSegmentGraph_at_join state i).1 r
    · by_cases hb : b = !state
      · subst b
        rw [junctionSegment_right_terminal]
      · have hbs : b = state := by cases b <;> cases state <;> simp_all
        have h := (junctionSegmentGraph_at_join state (junctionRingPrev i)).2
        rw [junctionRingNext_prev] at h
        rw [junctionSegment, ite_eq_right hb, hbs]
        exact h
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨-, i, j, rfl, rfl⟩ := h
      exact (junctionSegment_port_mate state i j).trans ih
  · intro h
    have hf := (root_reachable f).symm
    rw [← h] at hf
    exact (root_reachable e).trans hf

/-- The other facing terminal of the same ring join. A right-facing terminal travels to the
next junction and a left-facing terminal to the preceding junction. -/
def junctionTerminalMate {n : ℕ} (state : Bool) (p : Fin n × Bool) : Fin n × Bool :=
  (if p.2 = !state then junctionRingNext p.1 else junctionRingPrev p.1, !p.2)

private theorem junctionRingPrev_eq_iff {n : ℕ} {i j : Fin n} :
    junctionRingPrev i = j ↔ i = junctionRingNext j := by
  constructor
  · intro h
    rw [← h, junctionRingNext_prev]
  · rintro rfl
    exact junctionRingPrev_next _

/-- A join contains exactly the terminal and its facing mate, expressed by the join label. -/
theorem junctionSegment_terminal_eq_iff {n : ℕ} (state : Bool) (p q : Fin n × Bool) :
    junctionSegment state (.inr q) = junctionSegment state (.inr p) ↔
      q = p ∨ q = junctionTerminalMate state p := by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  have hrev : i = junctionRingPrev j ↔ j = junctionRingNext i :=
    eq_comm.trans junctionRingPrev_eq_iff
  cases state <;> cases b <;> cases c <;>
    simp [junctionSegment, junctionTerminalMate, junctionRingPrev_eq_iff, hrev, eq_comm]

/-- Preceding a position in the alternating terminal order goes to the preceding junction and
changes the terminal side. -/
theorem junctionRingPort_prev {n : ℕ} (i : Fin (2 * n)) :
    junctionRingPort n (junctionRingPrev i) =
      (junctionRingPrev (junctionRingPort n i).1, !(junctionRingPort n i).2) := by
  have h := junctionRingPort_next (junctionRingPrev i)
  rw [junctionRingNext_prev] at h
  have hv := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  apply Prod.ext
  · rw [hv, junctionRingPrev_next]
  · rw [hb, Bool.not_not]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
