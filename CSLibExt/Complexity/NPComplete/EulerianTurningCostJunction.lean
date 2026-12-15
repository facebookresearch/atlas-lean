/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCyclicOrder

public import Mathlib.Data.Fin.Basic
public import MathlibExt.Combinatorics.SimpleGraph.EulerianTurningCost
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Local transition choices of an eight-valent junction

In cyclic order the half-edges are the first terminal, three left rails, the second terminal,
and three right rails. A zero-cost transition may pair only consecutive half-edges. Each
junction has exactly two such matchings; the Boolean state selects which matching it uses.
At consecutive junctions the rail order is reversed, as it is for parallel edges in the plane.

## References

[J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity
of Eulerian circuits with turning costs* (§5.2, Figure 8)][ellisMonaghan2013turningCosts].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- **The two adjacent matchings of an eight-valent junction.**
The mate of a half-edge in one of the two adjacent matchings of an eight-valent junction.
State `false` pairs `0` with `1`, `2` with `3`, `4` with `5`, and `6` with `7`. State `true`
shifts this matching by one, taking indices cyclically.

Source: [Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with
turning costs* (§5.2, Figure 8)][ellisMonaghan2013turningCosts]. -/
def junctionMate (state : Bool) (i : Fin 8) : Fin 8 := alternatingCyclicMate state i

/- In the octagonal order the common cyclic pairing agrees with modular steps by one. -/
theorem junctionMate_eq_add_sub : ∀ (state : Bool) (i : Fin 8),
    junctionMate state i = if (i.val % 2 == 0) == !state then i + 1 else i - 1 := by
  decide

/- Each state pairs consecutive half-edges, and following the pairing twice gives back the
original half-edge. -/
theorem junctionMate_involutive_adjacent (state : Bool) :
    Function.Involutive (junctionMate state) ∧
      ∀ i, junctionMate state i = i + 1 ∨ junctionMate state i = i - 1 := by
  cases state <;> constructor <;> intro i <;> fin_cases i <;> decide

/- An involutive matching that pairs only consecutive half-edges of the junction is one of the
junction's two alternating matchings. -/
theorem exists_eq_junctionMate (mate : Fin 8 → Fin 8) (hinv : Function.Involutive mate)
    (hadj : ∀ i, mate i = i + 1 ∨ mate i = i - 1) : ∃ state, mate = junctionMate state := by
  have flip {i j : Fin 8} (h : mate i = j) : mate j = i := by rw [← h, hinv i]
  have forward (i : Fin 8) (hne : mate (i - 1) ≠ i) : mate i = i + 1 := by
    rcases hadj i with h | h
    · exact h
    · exact (hne (flip h)).elim
  rcases hadj 0 with h0 | h0
  · change mate 0 = 1 at h0
    have h1 := flip h0
    have h2 : mate 2 = 3 := forward 2 (by change mate 1 ≠ 2; rw [h1]; decide)
    have h3 := flip h2
    have h4 : mate 4 = 5 := forward 4 (by change mate 3 ≠ 4; rw [h3]; decide)
    have h5 := flip h4
    have h6 : mate 6 = 7 := forward 6 (by change mate 5 ≠ 6; rw [h5]; decide)
    have h7 := flip h6
    refine ⟨false, funext fun i => ?_⟩
    fin_cases i <;>
      first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
  · change mate 0 = 7 at h0
    have h7 := flip h0
    have h1 : mate 1 = 2 := forward 1 (by change mate 0 ≠ 1; rw [h0]; decide)
    have h2 := flip h1
    have h3 : mate 3 = 4 := forward 3 (by change mate 2 ≠ 3; rw [h2]; decide)
    have h4 := flip h3
    have h5 : mate 5 = 6 := forward 5 (by change mate 4 ≠ 5; rw [h4]; decide)
    have h6 := flip h5
    refine ⟨true, funext fun i => ?_⟩
    fin_cases i <;>
      first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

/- The half-edge of a rail on the indicated side of the junction. The left rails occupy
positions `1, 2, 3` and the right rails occupy `5, 6, 7`. -/
def junctionRail (right : Bool) (rail : Fin 3) : Fin 8 :=
  if right then ⟨rail.val + 5, by omega⟩ else ⟨rail.val + 1, by omega⟩

/- The terminal paired with a rail on the indicated side in the given state. -/
def junctionTerminal (state right : Bool) : Fin 8 := if state = right then 0 else 4

/- Two adjacent junctions, with rail order reversed across their join, close a pair of rails at
both ends exactly when the junctions are in different states. -/
theorem exists_closed_junction_rails_iff (a b : Bool) :
    (∃ i j : Fin 3, i ≠ j ∧
      junctionMate a (junctionRail true i) = junctionRail true j ∧
      junctionMate b (junctionRail false i.rev) = junctionRail false j.rev) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/- Equal junction states connect their facing terminals through all three distinct rails.
Each rail reaches the second junction at its reversed index. The path starts at the first
junction, turns at the second, then turns at the first before reaching the second terminal. -/
theorem exists_junction_rail_path (state : Bool) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      junctionMate state (junctionRail true i) = junctionTerminal state true ∧
      junctionMate state (junctionRail false i.rev) = junctionRail false j.rev ∧
      junctionMate state (junctionRail true j) = junctionRail true k ∧
      junctionMate state (junctionRail false k.rev) = junctionTerminal state false := by
  cases state <;> decide

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {V E : Type*} {M : EdgeIndexedMultigraph V E}

/- If every paired set of ports of a transition system is adjacent in the cyclic port order,
then that transition system uses one of the two junction states. -/
theorem exists_junction_state {v : V} {T : Finset (Sym2 E)}
    (ports : Fin 8 ≃ {e // M.Inc v e}) (hT : M.IsTransitionSystem v T)
    (hadj : ∀ i j, s((ports i).val, (ports j).val) ∈ T → j = i + 1 ∨ j = i - 1) :
    ∃ state, ∀ i, s((ports i).val, (ports (junctionMate state i)).val) ∈ T := by
  obtain ⟨mate, hinv, hmem⟩ := exists_transitionMate hT
  let f := fun i => ports.symm (mate (ports i))
  have hports (i : Fin 8) : ports (f i) = mate (ports i) := ports.apply_symm_apply _
  have hf : Function.Involutive f := by
    intro i
    change ports.symm (mate (ports (f i))) = i
    rw [hports, hinv, ports.symm_apply_apply]
  have hpair (i : Fin 8) : s((ports i).val, (ports (f i)).val) ∈ T := by
    rw [hports]
    exact (hmem (ports i)).2
  obtain ⟨state, hs⟩ := exists_eq_junctionMate f hf (fun i => hadj i (f i) (hpair i))
  exact ⟨state, fun i => by simpa only [← hs] using hpair i⟩

/-- **Joined junctions have the same state in a zero-cost Eulerian circuit.**
In an Eulerian circuit, the states of two joined junctions must agree. A disagreement pairs
two parallel rails with each other at both ends, while a terminal supplies a third edge outside
that two-edge circuit. State agreement is derived here; the source proves that each subtrail
through its variable replacement connects consecutive ports.

Source: [Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with
turning costs* (§5.2, proof of Theorem 4, p. 11, Figure 8)][ellisMonaghan2013turningCosts]. -/
theorem junction_states_eq_of_isEulerian [DecidableEq V] [DecidableEq E]
    {u x y : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) (hxy : x ≠ y)
    (px : Fin 8 ≃ {e // M.Inc x e}) (py : Fin 8 ≃ {e // M.Inc y e}) {a b : Bool}
    (hjoin : ∀ i : Fin 3, (px (junctionRail true i)).val = (py (junctionRail false i.rev)).val)
    (hx : ∀ i, s((px i).val, (px (junctionMate a i)).val) ∈ p.transitionSystem x)
    (hy : ∀ i, s((py i).val, (py (junctionMate b i)).val) ∈ p.transitionSystem y) : a = b := by
  by_contra hne
  obtain ⟨i, j, -, hijx, hijy⟩ := (exists_closed_junction_rails_iff a b).mpr hne
  let rail (k : Fin 3) := (px (junctionRail true k)).val
  have railEnds (k : Fin 3) : M.ends (rail k) = s(x, y) := by
    apply (Sym2.mem_and_mem_iff hxy).mp
    refine ⟨(M.inc_iff x _).mp (px (junctionRail true k)).prop, (M.inc_iff y _).mp ?_⟩
    change M.Inc y ((px (junctionRail true k)).val)
    rw [hjoin k]
    exact (py (junctionRail false k.rev)).prop
  have hturnX : s(rail i, rail j) ∈ p.transitionSystem x := by
    simpa only [rail, hijx] using hx (junctionRail true i)
  have hturnY : s(rail i, rail j) ∈ p.transitionSystem y := by
    simp only [rail, hjoin]
    simpa only [hijy] using hy (junctionRail false i.rev)
  have outside (k : Fin 3) : (px 0).val ≠ rail k := by
    intro h
    have hs := congrArg Fin.val (px.injective (Subtype.ext h))
    change 0 = k.val + 5 at hs
    omega
  exact false_of_closed_parallelPair hp (railEnds i) (railEnds j) (outside i) (outside j)
    hturnX hturnY

/- The terminal at position `i` in the alternating order around the junction ring. The first
component identifies the junction and the second selects its right (`true`) or left (`false`)
terminal. The order begins at the right terminal of junction `0`, then uses the left terminal
of junction `1`, and continues, switching sides at each step. -/
def junctionRingPort (n : ℕ) (i : Fin (2 * n)) : Fin n × Bool :=
  (⟨if i.val < n then i.val else i.val - n, by split <;> omega⟩, i.val % 2 == 0)

/- If the ring has an odd number of junctions, the alternating port order visits every terminal
exactly once. The two positions with a given junction index have opposite parity. -/
theorem junctionRingPort_bijective {n : ℕ} (hn : Odd n) :
    Function.Bijective (junctionRingPort n) := by
  obtain ⟨q, hq⟩ := hn
  constructor
  · intro i j h
    have hindex := congrArg (fun p : Fin n × Bool => p.1.val) h
    change (if i.val < n then i.val else i.val - n) =
      (if j.val < n then j.val else j.val - n) at hindex
    have hparity : (i.val % 2 = 0 ↔ j.val % 2 = 0) := by
      have hs := congrArg (fun p : Fin n × Bool => p.2 = true) h
      simpa [junctionRingPort] using Iff.of_eq hs
    apply Fin.ext
    split at hindex <;> split at hindex <;> omega
  · rintro ⟨i, right⟩
    by_cases hs : (i.val % 2 == 0) = right
    · refine ⟨⟨i.val, by omega⟩, Prod.ext ?_ hs⟩
      apply Fin.ext
      change (if i.val < n then i.val else i.val - n) = i.val
      rw [ite_eq_left i.isLt]
    · refine ⟨⟨i.val + n, by omega⟩, Prod.ext ?_ ?_⟩
      · apply Fin.ext
        change (if i.val + n < n then i.val + n else i.val + n - n) = i.val
        rw [ite_eq_right (by omega)]
        omega
      · change ((i.val + n) % 2 == 0) = right
        cases right <;> simp_all <;> omega

/- Advancing one position in the alternating terminal order advances one junction and swaps
terminal sides, including at the cyclic join. -/
theorem junctionRingPort_next {n : ℕ} (i : Fin (2 * n)) :
    junctionRingPort n (junctionRingNext i) =
      (junctionRingNext (junctionRingPort n i).1, !(junctionRingPort n i).2) := by
  have hi := i.isLt
  apply Prod.ext
  · apply Fin.ext
    simp only [junctionRingPort, junctionRingNext]
    split <;> split <;> split <;> (try split) <;> omega
  · change ((if i.val + 1 < 2 * n then i.val + 1 else 0) % 2 == 0) = !(i.val % 2 == 0)
    split
    · by_cases h : i.val % 2 = 0
      · have hs : (i.val + 1) % 2 ≠ 0 := by omega
        simp [h, hs]
      · have hs : (i.val + 1) % 2 = 0 := by omega
        simp [h, hs]
    · have h : i.val % 2 ≠ 0 := by omega
      simp [h]

/- If the rails join consecutive distinct junctions around a ring, an Eulerian circuit uses the
same state at every junction. This rules out changing the state partway around a variable ring. -/
theorem junctionRing_state_eq_of_isEulerian [DecidableEq V] [DecidableEq E] {n : ℕ}
    {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) (node : Fin n → V)
    (ports : ∀ i, Fin 8 ≃ {e // M.Inc (node i) e}) (state : Fin n → Bool)
    (hdist : ∀ i, node i ≠ node (junctionRingNext i))
    (hjoin : ∀ i (j : Fin 3), (ports i (junctionRail true j)).val =
      (ports (junctionRingNext i) (junctionRail false j.rev)).val)
    (hstate : ∀ i j, s((ports i j).val, (ports i (junctionMate (state i) j)).val) ∈
      p.transitionSystem (node i)) (i j : Fin n) : state i = state j := by
  have hn : 0 < n := by have := i.isLt; omega
  have hstep (k : Fin n) : state k = state (junctionRingNext k) :=
    junction_states_eq_of_isEulerian hp (hdist k) (ports k) (ports (junctionRingNext k))
      (hjoin k) (hstate k) (hstate (junctionRingNext k))
  have hconst (k : ℕ) (hk : k < n) : state ⟨k, hk⟩ = state ⟨0, hn⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hpre : k < n := by omega
      have hnext : junctionRingNext (⟨k, hpre⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext (ite_eq_left hk)
      have h := hstep ⟨k, hpre⟩
      rw [hnext] at h
      exact h.symm.trans (ih hpre)
  exact (hconst i.val i.isLt).trans (hconst j.val j.isLt).symm

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
