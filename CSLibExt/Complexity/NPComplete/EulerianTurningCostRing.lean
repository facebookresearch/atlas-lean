/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostJunction
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# The loopless multigraph of the variable ring

An edge identity gives either a link of the ring and one of its three parallel rails, or a
junction and a side of its terminal. The terminal endpoints are distinct until connected to
the neighboring parts of the reduction.

## References

[Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with turning costs*
(§5.2, Figure 8)][ellisMonaghan2013turningCosts].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

/- A ring vertex is a junction or the outside endpoint of one of the junction's two terminal
edges. The Boolean labels the terminals on its left (`false`) and right (`true`). -/
abbrev JunctionRingVertex (n : ℕ) := Fin n ⊕ (Fin n × Bool)

/- A ring edge is one of three rails between a junction and its successor, or one of two
terminal edges at a junction. -/
abbrev JunctionRingEdge (n : ℕ) := (Fin n × Fin 3) ⊕ (Fin n × Bool)

/- Endpoints of the variable ring before its terminal edges are attached to other components. -/
def junctionRingEnds {n : ℕ} : JunctionRingEdge n → Sym2 (JunctionRingVertex n)
  | .inl (i, _) => s(.inl i, .inl (junctionRingNext i))
  | .inr (i, b) => s(.inl i, .inr (i, b))

/-- **Variable ring as a loopless edge-indexed multigraph.**
For `n ≥ 2` junctions `0, …, n - 1`, there are three parallel rails `(i, r)` with `r < 3`
from junction `i` to junction `i + 1` modulo `n`. Each junction `i` also has two terminal
edges `(i, b)` to distinct terminal vertices `(i, false)` and `(i, true)`. Parallel rails
are distinct edges, so every junction is incident to eight edges.

Source: The graph construction follows [Ellis-Monaghan et al., *DNA origami
and the complexity of Eulerian circuits with turning costs*
(§5.2, Theorem 4)][ellisMonaghan2013turningCosts]. -/
def junctionRingGraph {n : ℕ} (hn : 2 ≤ n) :
    EdgeIndexedMultigraph (JunctionRingVertex n) (JunctionRingEdge n) where
  ends := junctionRingEnds
  loopless e v he := by
    rcases e with ⟨i, _⟩ | ⟨i, b⟩
    · change s(Sum.inl i, Sum.inl (junctionRingNext i)) = s(v, v) at he
      rcases Sym2.eq_iff.mp he with h | h <;>
        exact junctionRingNext_ne_self hn i (Sum.inl.inj (h.2.trans h.1.symm))
    · change s(Sum.inl i, Sum.inr (i, b)) = s(v, v) at he
      rcases Sym2.eq_iff.mp he with h | h <;> exact Sum.inl_ne_inr (h.1.trans h.2.symm)

/- An unattached terminal endpoint is incident to just its terminal edge. -/
theorem junctionRing_inc_terminal_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (b : Bool)
    (e : JunctionRingEdge n) :
    (junctionRingGraph hn).Inc (.inr (i, b)) e ↔ e = .inr (i, b) := by
  rw [(junctionRingGraph hn).inc_iff]
  rcases e with ⟨j, r⟩ | ⟨j, c⟩
  · simp [junctionRingGraph, junctionRingEnds, Sym2.mem_iff]
  · simp only [junctionRingGraph, junctionRingEnds, Sym2.mem_iff, Sum.inr_ne_inl, false_or,
      Sum.inr.injEq]
    exact eq_comm

/- An unattached terminal endpoint has degree one. -/
theorem junctionRing_degree_terminal {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (b : Bool) :
    (junctionRingGraph hn).degree (.inr (i, b)) = 1 := by
  rw [degree_eq_ncard_inc]
  have he : {e | (junctionRingGraph hn).Inc (.inr (i, b)) e} = {Sum.inr (i, b)} :=
    Set.ext fun e => (junctionRing_inc_terminal_iff hn i b e).trans Set.mem_singleton_iff.symm
  rw [he, Set.ncard_singleton]

/- The edge at a cyclically numbered port of a junction. Incoming rail indices are reversed
when read at the successor, while outgoing rail indices are in increasing order. -/
def junctionRingPortEdge {n : ℕ} (i : Fin n) (p : Fin 8) : JunctionRingEdge n :=
  match p.val with
  | 0 => .inr (i, false)
  | 1 => .inl (junctionRingPrev i, 2)
  | 2 => .inl (junctionRingPrev i, 1)
  | 3 => .inl (junctionRingPrev i, 0)
  | 4 => .inr (i, true)
  | 5 => .inl (i, 0)
  | 6 => .inl (i, 1)
  | _ => .inl (i, 2)

/- The port number of an incident edge. For other edges the result is unspecified. -/
def junctionRingPortNumber {n : ℕ} (i : Fin n) : JunctionRingEdge n → Fin 8
  | .inr (_, b) => if b then 4 else 0
  | .inl (j, r) => if j = i then junctionRail true r else junctionRail false r.rev

@[simp]
theorem junctionRingPortEdge_right {n : ℕ} (i : Fin n) (r : Fin 3) :
    junctionRingPortEdge i (junctionRail true r) = .inl (i, r) := by
  fin_cases r <;> rfl

@[simp]
theorem junctionRingPortEdge_left {n : ℕ} (i : Fin n) (r : Fin 3) :
    junctionRingPortEdge i (junctionRail false r) = .inl (junctionRingPrev i, r.rev) := by
  fin_cases r <;> rfl

/- Reading the local port number after selecting its edge recovers that port. -/
theorem junctionRingPortNumber_leftInverse {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Function.LeftInverse (junctionRingPortNumber i) (junctionRingPortEdge i) := by
  have hprev : junctionRingPrev i ≠ i := fun h =>
    junctionRingNext_ne_self hn i ((congrArg junctionRingNext h).symm.trans
      (junctionRingNext_prev i))
  intro p
  fin_cases p <;> simp [junctionRingPortNumber, junctionRingPortEdge, junctionRail, hprev]

/-- **The eight ports enumerate exactly the incident edges of a junction.**
The eight ports at a junction enumerate exactly its incident edges, without repetition.

Source: The graph construction follows [Ellis-Monaghan et al., *DNA origami
and the complexity of Eulerian circuits with turning costs*
(§5.2, Theorem 4)][ellisMonaghan2013turningCosts]. -/
noncomputable def junctionRingPortEquiv {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Fin 8 ≃ {e // (junctionRingGraph hn).Inc (.inl i) e} := by
  let incident (p : Fin 8) : (junctionRingGraph hn).Inc (.inl i) (junctionRingPortEdge i p) := by
    rw [(junctionRingGraph hn).inc_iff]
    fin_cases p <;>
      simp [junctionRingGraph, junctionRingEnds, junctionRingPortEdge, Sym2.mem_iff]
  let ports (p : Fin 8) : {e // (junctionRingGraph hn).Inc (.inl i) e} :=
    ⟨junctionRingPortEdge i p, incident p⟩
  refine Equiv.ofBijective ports ⟨?_, ?_⟩
  · intro p q hpq
    exact (junctionRingPortNumber_leftInverse hn i).injective (congrArg Subtype.val hpq)
  · rintro ⟨e, he⟩
    rw [(junctionRingGraph hn).inc_iff] at he
    rcases e with ⟨j, r⟩ | ⟨j, b⟩
    · have hj : i = j ∨ i = junctionRingNext j := by
        simpa [junctionRingGraph, junctionRingEnds, Sym2.mem_iff] using he
      rcases hj with rfl | rfl
      · exact ⟨junctionRail true r, Subtype.ext (junctionRingPortEdge_right _ _)⟩
      · refine ⟨junctionRail false r.rev, Subtype.ext ?_⟩
        change junctionRingPortEdge (junctionRingNext j) (junctionRail false r.rev) = .inl (j, r)
        simp only [junctionRingPortEdge_left, junctionRingPrev_next, Fin.rev_rev]
    · have hj : i = j := by
        simpa [junctionRingGraph, junctionRingEnds, Sym2.mem_iff] using he
      subst j
      cases b
      · exact ⟨0, Subtype.ext rfl⟩
      · exact ⟨4, Subtype.ext rfl⟩

/- Each junction of the variable ring has degree exactly eight. -/
theorem junctionRing_degree_junction {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (junctionRingGraph hn).degree (.inl i) = 8 := by
  rw [degree_eq_ncard_inc, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (junctionRingPortEquiv hn i).symm).trans (Nat.card_fin 8)

/- The unattached ring has maximum degree at most eight. -/
theorem junctionRing_maxDegree_le_eight {n : ℕ} (hn : 2 ≤ n) :
    (junctionRingGraph hn).maxDegree ≤ 8 := by
  rw [EdgeIndexedMultigraph.maxDegree]
  refine Finset.sup_le fun v _ => ?_
  rcases v with i | ⟨i, b⟩
  · rw [junctionRing_degree_junction]
  · rw [junctionRing_degree_terminal]
    decide

/- The right rail at a junction and the reversed left rail at its successor are the same edge.
This is the hypothesis needed to transfer the equality of states to the variable ring. -/
theorem junctionRingPortEdge_join {n : ℕ} (i : Fin n) (r : Fin 3) :
    junctionRingPortEdge i (junctionRail true r) =
      junctionRingPortEdge (junctionRingNext i) (junctionRail false r.rev) := by
  simp only [junctionRingPortEdge_right, junctionRingPortEdge_left, junctionRingPrev_next,
    Fin.rev_rev]

/- The cyclic adjacency relation on the ports of a junction is symmetric. -/
theorem junction_adjacent_symm : ∀ i j : Fin 8,
    (j = i + 1 ∨ j = i - 1) ↔ (i = j + 1 ∨ i = j - 1) := by decide

/-- **Turning costs at a junction are determined by cyclic adjacency.**
In a loopless ring, port `0` of junction `i` is the terminal edge `(i, false)`. Ports `1, 2, 3`
are the incoming rails `(i - 1, 2)`, `(i - 1, 1)`, `(i - 1, 0)`, with indices modulo `n`.
Port `4` is the terminal edge `(i, true)`, and ports `5, 6, 7` are the outgoing rails
`(i, 0)`, `(i, 1)`, `(i, 2)`. The cost is zero for consecutive port numbers in the cyclic
order modulo eight and one otherwise. The same formula uses the assigned port numbers even
for nonincident edges. All pairings at a terminal vertex cost zero.

Source: [Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with
turning costs* (§5.2, Figure 8)][ellisMonaghan2013turningCosts]. -/
def junctionRingCosts {n : ℕ} : TurningCosts (JunctionRingVertex n) (JunctionRingEdge n)
  | .inl i => Sym2.lift ⟨
      fun e f =>
        if junctionRingPortNumber i f = junctionRingPortNumber i e + 1 ∨
            junctionRingPortNumber i f = junctionRingPortNumber i e - 1 then 0 else 1,
      fun e f => by
        dsimp only
        have hsymm := junction_adjacent_symm (junctionRingPortNumber i e)
          (junctionRingPortNumber i f)
        by_cases h : junctionRingPortNumber i f = junctionRingPortNumber i e + 1 ∨
            junctionRingPortNumber i f = junctionRingPortNumber i e - 1
        · rw [ite_eq_left h, ite_eq_left (hsymm.mp h)]
        · rw [ite_eq_right h, ite_eq_right (hsymm.not.mp h)]⟩
  | .inr _ => fun _ => 0

/- A pair at a junction has zero cost exactly when its port numbers are adjacent. -/
theorem junctionRingCosts_eq_zero_iff {n : ℕ} (i : Fin n) (e f : JunctionRingEdge n) :
    junctionRingCosts (.inl i) s(e, f) = 0 ↔
      junctionRingPortNumber i f = junctionRingPortNumber i e + 1 ∨
        junctionRingPortNumber i f = junctionRingPortNumber i e - 1 := by
  rw [junctionRingCosts, Sym2.lift_mk]
  change (if junctionRingPortNumber i f = junctionRingPortNumber i e + 1 ∨
      junctionRingPortNumber i f = junctionRingPortNumber i e - 1 then (0 : NNRat) else 1) = 0 ↔ _
  split <;> simp_all

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
