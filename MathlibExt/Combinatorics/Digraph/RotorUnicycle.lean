/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.LabeledDigraph
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# One chip, one turn of each rotor

A rotor points to the most recently used edge at its vertex. Advance *before* moving the chip.
-/
namespace MetaMathlibExt.LabeledDigraph.Rotor
open Function Finset Equiv
variable {V E L : Type*} (G : LabeledDigraph V E L)

/-- **Cyclic orders of outgoing edges.** The successor permutation of edge identities acts
as a single cycle on every source fiber. Two parallel edges may have the same label value;
the order is on the edges themselves. Singleton fibers have the identity as their successor.

Source: Holroyd, Levine, Mészáros, Peres, Propp and Wilson, [*Chip-firing and rotor-routing on directed graphs*, §3, p. 12, before Definition 3.1](https://arxiv.org/pdf/0801.3306v4#page=12). -/
public structure Order where
  /-- Next edge in cyclic order. -/
  next : Perm E
  /-- Every outgoing fiber is one orbit, with no change of source. -/
  cycle : ∀ v, next.IsCycleOn {e | G.src e = v}

/-- **Single-chip rotor state.** In addition to the chip location, remember the outgoing
edge currently selected at *every* vertex. A state itself witnesses the absence of sinks.

Source: Holroyd et al., [§3, Definition 3.1, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
@[ext] public structure State where
  /-- Current vertex of the chip. -/
  chip : V
  /-- The outgoing edge currently selected at each vertex. -/
  rotor : V → E
  /-- The rotor at a vertex really points along an edge from it. -/
  valid : ∀ v, G.src (rotor v) = v
variable {G} (o : Order G) (s : State G)

private lemma src_next (e : E) : G.src (o.next e) = G.src e :=
  (o.cycle (G.src e)).apply_mem_iff.mpr rfl

/-- **Rotor-router transition.** Advance the rotor at the current vertex, cross its new
edge, and leave every other rotor unchanged. The head of the traversed edge is the new chip
location, including when the edge is a loop.

Source: Holroyd et al., [§3, Definition 3.1, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
@[expose] public def step [DecidableEq V] (o : Order G) (s : State G) : State G where
  chip := G.tgt (o.next (s.rotor s.chip))
  rotor := update s.rotor s.chip (o.next (s.rotor s.chip))
  valid v := by by_cases h : v = s.chip <;> simp [h, update_of_ne, src_next, s.valid]

/-- **Unicycle with the chip on the cycle.** Every vertex reaches the chip by following
current rotors. In particular the successor of the chip reaches it again: the chip is on
the unique directed rotor cycle. Equivalently, removing its outgoing rotor leaves all
vertices directed toward the chip.

Source: Holroyd et al., [§3, after Definition 3.2, pp. 12–13](https://arxiv.org/pdf/0801.3306v4#page=12). -/
@[expose] public def Unicycle : Prop := ∀ v, ∃ k : ℕ, (G.tgt ∘ s.rotor)^[k] v = s.chip

variable [DecidableEq V]
/-- **Rotor state after a finite number of steps.** Iterate the deterministic advance-and-move
rule starting at the specified full state, with time zero denoting the initial state.

Source: Holroyd et al., [§3, Definition 3.2, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
public abbrev atTime (k : ℕ) := (step o)^[k] s
/-- **Edge traversed at time $k$.** Times start at zero, so the first edge is the successor
of the initial rotor at the initial chip location. The edge identity is retained even when
other edges have the same endpoints.

Source: Holroyd et al., [§3, Definition 3.1, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
@[expose] public def arc (k : ℕ) : E := o.next ((atTime o s k).rotor (atTime o s k).chip)

private lemma time_succ (k : ℕ) : atTime o s (k + 1) = step o (atTime o s k) :=
  iterate_succ_apply' ..

private lemma from_arc (k : ℕ) : G.src (arc o s k) = (atTime o s k).chip :=
  (src_next ..).trans ((atTime o s k).valid _)

private lemma to_arc (k : ℕ) : G.tgt (arc o s k) = (atTime o s (k + 1)).chip := by
  rw [time_succ]; rfl

private def back : ℕ → List E
  | 0 => []
  | k + 1 => arc o s k :: back k

private abbrev amount (p : E → V) (k : ℕ) (v : V) :=
  ((back o s k).filter fun e => decide (p e = v)).length

private lemma amount_succ (p : E → V) (k : ℕ) (v : V) :
    amount o s p (k + 1) v = amount o s p k v + if p (arc o s k) = v then 1 else 0 := by
  by_cases h : p (arc o s k) = v <;> simp [amount, back, h]

private lemma length_back (k : ℕ) : (back o s k).length = k := by induction k <;> simp [back, *]

private lemma rotor_at (k : ℕ) (v : V) :
    (atTime o s k).rotor v = (o.next ^ amount o s G.src k v) (s.rotor v) := by
  induction k with
  | zero => simp [amount, back, atTime]
  | succ k ih =>
    rw [time_succ, amount_succ, from_arc]; change update _ _ _ v = _
    by_cases h : (atTime o s k).chip = v
    · rw [← h] at ih ⊢; simpa [pow_succ', Perm.mul_apply] using congrArg o.next ih
    · simp [h, update_of_ne (Ne.symm h), ih]

private lemma arc_at (k : ℕ) :
    arc o s k = (o.next ^ amount o s G.src k (atTime o s k).chip)
      (o.next (s.rotor (atTime o s k).chip)) := by
  unfold arc; rw [rotor_at, ← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply]

private lemma used_iff (k : ℕ) {e : E} {v : V} (src : G.src e = v) :
    e ∈ back o s k ↔ ∃ j < amount o s G.src k v, (o.next ^ j) (o.next (s.rotor v)) = e := by
  induction k with
  | zero => simp [back, amount]
  | succ k ih =>
    rw [back, List.mem_cons, ih, amount_succ, from_arc]; by_cases when : (atTime o s k).chip = v
    · rw [ite_eq_left when]; have ar := arc_at o s k; rw [when] at ar
      constructor
      · rintro (rfl | ⟨j, lt, h⟩)
        · exact ⟨_, Nat.lt_succ_self _, ar.symm⟩
        · exact ⟨j, by omega, h⟩
      · rintro ⟨j, lt, h⟩; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less | rfl
        · exact Or.inr ⟨_, less, h⟩
        · exact Or.inl (h.symm.trans ar.symm)
    · rw [ite_eq_right when, add_zero]; apply or_iff_right; intro eq
      exact when ((from_arc o s k).symm.trans (eq ▸ src))

private lemma flow (k : ℕ) (v : V) :
    amount o s G.src k v + (if (atTime o s k).chip = v then 1 else 0) =
      amount o s G.tgt k v + if s.chip = v then 1 else 0 := by
  induction k with
  | zero => by_cases h : s.chip = v <;> simp [amount, back, atTime, h]
  | succ k ih => rw [amount_succ, amount_succ, from_arc, to_arc]; split_ifs at * <;> omega

variable [Fintype E]

private abbrev fiber (p : E → V) (v : V) := univ.filter fun e => p e = v

/-- **Eulerian degree balance.** The number of incoming edge identities equals the number
of outgoing edge identities at each vertex, counting a loop in both fibers. A unicycle already
connects all vertices to the chip; no separate connectivity assumption is needed below.

Source: Holroyd et al., [§4, Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25), for Eulerian digraphs. -/
@[expose] public def Balanced (G : LabeledDigraph V E L) :=
  ∀ v, (univ.filter fun e => G.src e = v).card = (univ.filter fun e => G.tgt e = v).card

private lemma seen [DecidableEq E] (p : E → V) (k : ℕ) (v : V) (nd : (back o s k).Nodup) :
    amount o s p k v = ((back o s k).toFinset ∩ fiber p v).card := by
  unfold amount; rw [← List.toFinset_card_of_nodup (nd.filter _)]; congr 1; ext e; simp [fiber]

private lemma cap (p : E → V) {k : ℕ} (v : V) (nd : (back o s k).Nodup) :
    amount o s p k v ≤ (fiber p v).card := by
  classical
  rw [seen o s p k v nd]; exact card_le_card inter_subset_right

private lemma all_at (p : E → V) {k : ℕ} (v : V) (nd : (back o s k).Nodup) :
    amount o s p k v = (fiber p v).card ↔ ∀ e, p e = v → e ∈ back o s k := by
  classical
  rw [seen o s p k v nd]
  have sub : (back o s k).toFinset ∩ fiber p v ⊆ fiber p v := inter_subset_right
  have iff : _ ↔ (back o s k).toFinset ∩ fiber p v = fiber p v :=
    ⟨fun eq => eq_of_subset_of_card_le sub eq.ge, congrArg Finset.card⟩
  rw [iff, inter_eq_right]
  exact ⟨fun h e he => List.mem_toFinset.mp (h (mem_filter.mpr ⟨mem_univ _, he⟩)),
    fun h e he => List.mem_toFinset.mpr (h e (mem_filter.mp he).2)⟩

private lemma next_in {k : ℕ} (nd : (back o s k).Nodup) (mem : arc o s k ∈ back o s k) :
    amount o s G.src k (atTime o s k).chip = (fiber G.src (atTime o s k).chip).card := by
  let v := (atTime o s k).chip; let z := o.next (s.rotor v)
  have hz : z ∈ fiber G.src v := mem_filter.mpr ⟨mem_univ _, (src_next o _).trans (s.valid v)⟩
  have cycle : o.next.IsCycleOn (fiber G.src v : Set E) := by simpa [fiber] using o.cycle v
  have ⟨j, lt, eq⟩ := (used_iff o s k (from_arc o s k)).mp mem
  apply le_antisymm (cap o s _ _ nd); by_contra! small
  have inj := cycle.injOn_pow_apply hz
  exact (Nat.ne_of_lt lt) (inj (lt.trans small) small (eq.trans (arc_at o s k)))

private lemma last_in {k : ℕ} (nd : (back o s k).Nodup) (v : V) (mem : s.rotor v ∈ back o s k) :
    amount o s G.src k v = (fiber G.src v).card := by
  obtain ⟨j, lt, eq⟩ := (used_iff o s k (s.valid v)).mp mem
  have hz : s.rotor v ∈ fiber G.src v := mem_filter.mpr ⟨mem_univ _, s.valid v⟩
  have cycle : o.next.IsCycleOn (fiber G.src v : Set E) := by simpa [fiber] using o.cycle v
  have dvd := (cycle.pow_apply_eq hz (n := j + 1)).mp (by simpa [pow_succ, Perm.mul_apply] using eq)
  have lower := Nat.le_of_dvd (Nat.succ_pos _) dvd; have upper := cap o s G.src v nd; omega

private lemma no_repeat (bal : Balanced G) (uni : Unicycle s) {k : ℕ} (early : k < Fintype.card E)
    (nd : (back o s k).Nodup) : arc o s k ∉ back o s k := by
  classical
  intro repeatEdge
  let r := (atTime o s k).chip; let Full (v : V) := amount o s G.src k v = (fiber G.src v).card
  have fullR : Full r := next_in o s nd repeatEdge
  -- An exhausted current vertex has already sent its entire outdegree. It cannot accept
  -- an extra arrival, so conservation forces it to be the starting chip.
  have closed : r = s.chip := by
    by_contra ne; have net := flow o s k r; have incoming := cap o s G.tgt r nd
    rw [show (atTime o s k).chip = r from rfl, ite_eq_left rfl, ite_eq_right (Ne.symm ne)] at net
    change amount o s G.src k r = (fiber G.src r).card at fullR
    have b : (fiber G.src r).card = (fiber G.tgt r).card := bal r; rw [b] at fullR; omega
  have equal (v) : amount o s G.src k v = amount o s G.tgt k v := by
    have net := flow o s k v; change _ + (if r = v then 1 else 0) = _ at net
    rw [closed] at net; exact Nat.add_right_cancel net
  -- On a closed prefix, exhausting any vertex uses all its incoming edges. In particular
  -- its predecessors' initial rotors have fired, and those rotors are last in their rounds.
  have propagate (v) (h : Full (G.tgt (s.rotor v))) : Full v := by
    let y := G.tgt (s.rotor v)
    have iy : amount o s G.tgt k y = (fiber G.tgt y).card :=
       (equal y).symm.trans (h.trans (bal y))
    exact last_in o s nd v ((all_at o s G.tgt y nd).mp iy _ rfl)
  have walk (t : ℕ) (v) : Full ((G.tgt ∘ s.rotor)^[t] v) → Full v := by
    induction t generalizing v with
    | zero => exact id
    | succ t ih => intro h; exact propagate v (ih _ h)
  have all (v) : Full v := by obtain ⟨t, h⟩ := uni v; exact walk t v (h ▸ (closed ▸ fullR))
  have setEq : (back o s k).toFinset = univ := eq_univ_of_forall fun e =>
     List.mem_toFinset.mpr ((all_at o s _ _ nd).mp (all (G.src e)) _ rfl)
  have size := congrArg Finset.card setEq
  rw [List.toFinset_card_of_nodup nd, length_back, card_univ] at size; omega

private lemma nodup {k : ℕ} (bal : Balanced G) (uni : Unicycle s) (le : k ≤ Fintype.card E) :
    (back o s k).Nodup := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have nd := ih (by omega)
    exact List.nodup_cons.mpr ⟨no_repeat o s bal uni (by omega) nd, nd⟩

private lemma entire [DecidableEq E] (bal : Balanced G) (uni : Unicycle s) :
    (back o s (Fintype.card E)).toFinset = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, List.toFinset_card_of_nodup (nodup o s bal uni le_rfl), length_back]

/-- **Rotor-router tour in traversal order.** Record the actual edges used by successive
steps, earliest first. For a balanced unicycle the first $|E|$ edges exhaust the entire edge
type without repetition.

Source: Holroyd et al., [§4, Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
@[expose] public def trace (n : ℕ) : List E := List.ofFn (fun i : Fin n => arc o s i.val)

omit [Fintype E] in
private lemma trace_eq_reverse (n : ℕ) : trace o s n = (back o s n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace, List.ofFn_succ', back, List.reverse_cons, List.concat_eq_append]
    change trace o s n ++ [arc o s n] = (back o s n).reverse ++ [arc o s n]
    rw [ih]

/-- **The first round of a balanced unicycle uses every directed edge exactly once.**
Suppose the initial state is a unicycle and indegree equals outdegree at every vertex.
Its first $|E|$ traversals form a permutation of the edge identities.
This includes loops and parallel
edges and counts no tour up to a change of starting point.

Source: Holroyd et al., [§4, Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem euler_tour [DecidableEq E] (bal : Balanced G) (uni : Unicycle s) :
    (trace o s (Fintype.card E)).Nodup ∧ (trace o s (Fintype.card E)).toFinset = univ := by
  simp only [trace_eq_reverse, List.nodup_reverse, List.toFinset_reverse]
  exact ⟨nodup o s bal uni le_rfl, entire o s bal uni⟩

/-- **One full turn at each vertex.** From a unicycle on a finite degree-balanced graph,
the first $|E|$ steps use each outgoing edge of each vertex once. Thus the number of
departures from each vertex equals its outdegree, including loops and parallel edges.

Source: Holroyd et al., [§4, Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem one_turn (bal : Balanced G) (uni : Unicycle s) (v : V) :
    ((trace o s (Fintype.card E)).filter fun e => decide (G.src e = v)).length =
      (univ.filter fun e => G.src e = v).card := by
  classical
  have all (e : E) : e ∈ back o s (Fintype.card E) :=
    List.mem_toFinset.mp ((entire o s bal uni).symm ▸ mem_univ e)
  have turn := (all_at o s G.src v (nodup o s bal uni le_rfl)).mpr fun e _ => all e
  simpa [trace_eq_reverse, amount, List.filter_reverse] using turn

private lemma restore (bal : Balanced G) {k : ℕ} (nd : (back o s k).Nodup)
    (all : ∀ e : E, e ∈ back o s k) : atTime o s k = s := by
  have sat (p : E → V) (v : V) : amount o s p k v = (fiber p v).card :=
    (all_at o s p v nd).mpr fun e _ => all e
  apply State.ext
  · have net := flow o s k s.chip
    have b : (fiber G.src s.chip).card = (fiber G.tgt s.chip).card := bal _
    rw [sat, sat, b, ite_eq_left rfl] at net
    by_contra ne; change (atTime o s k).chip ≠ s.chip at ne; rw [ite_eq_right ne] at net; omega
  · funext v; rw [rotor_at, sat]
    have cycle : o.next.IsCycleOn (fiber G.src v : Set E) := by simpa [fiber] using o.cycle v
    exact cycle.pow_card_apply (mem_filter.mpr ⟨mem_univ _, s.valid v⟩)

/-- **Full-state return after the Euler round.** From a unicycle on a finite graph with
equal indegree and outdegree at every vertex, $|E|$ steps restore the chip and all rotors.
The assertion is about the entire state,
not merely the first time the chip revisits its starting vertex.

Source: Holroyd et al., [§4, Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem return_state (bal : Balanced G) (uni : Unicycle s) :
    atTime o s (Fintype.card E) = s := by
  classical
  exact restore o s bal (nodup o s bal uni le_rfl)
    (fun e => List.mem_toFinset.mp ((entire o s bal uni).symm ▸ mem_univ e))

omit [Fintype E] in
private lemma mem_back (t : ℕ) (e : E) : e ∈ back o s t ↔ ∃ i < t, arc o s i = e := by
  induction t with
  | zero => simp [back]
  | succ t ih =>
    rw [back, List.mem_cons, ih]; constructor
    · rintro (eq | ⟨i, hi, h⟩)
      · exact ⟨t, Nat.lt_succ_self _, eq.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact Or.inr ⟨i, lt, h⟩
      · exact Or.inl h.symm

/-- **Exact period of a balanced unicycle.** On a finite graph with equal indegree and
outdegree at every vertex, the least positive return time of the full unicycle state
is the number of directed edges. An earlier return would repeat its next edge
before the Euler round was complete, even if the chip alone had already returned.

Source: Holroyd et al., [§4, Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25); minimality follows from the edge traversal assertion. -/
public theorem exact_period (bal : Balanced G) (uni : Unicycle s) :
    minimalPeriod (step o) s = Fintype.card E := by
  have pos := Fintype.card_pos_iff.mpr ⟨s.rotor s.chip⟩
  have per : IsPeriodicPt (step o) (Fintype.card E) s := return_state o s bal uni
  apply le_antisymm (per.minimalPeriod_le pos); by_contra! lt
  let t := minimalPeriod (step o) s; have tp : 0 < t := per.minimalPeriod_pos pos
  have h := no_repeat o s bal uni lt (nodup o s bal uni lt.le)
  apply h; apply (mem_back ..).mpr; refine ⟨0, tp, ?_⟩
  unfold arc; simp [atTime, iterate_minimalPeriod]

/-- **Return-time divisibility for a balanced unicycle.** With fixed rotor orders and
equal indegree and outdegree at every vertex, a unicycle returns to its full initial
state exactly at the multiples of the edge count. This includes time zero.

Source: Holroyd et al., [§4, Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25), by repetition and minimality of the Euler round. -/
public theorem returns_iff (bal : Balanced G) (uni : Unicycle s) (t : ℕ) :
    atTime o s t = s ↔ Fintype.card E ∣ t := by
  rw [← exact_period o s bal uni]; exact isPeriodicPt_iff_minimalPeriod_dvd

/-- **Bijection between phases and directed edges.** From a unicycle on a finite graph
with equal indegree and outdegree at every vertex, each of the first $|E|$ times indexes
a different edge. Each edge has exactly one phase, even when edge labels coincide.

Source: Holroyd et al., [§4, Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem phases (bal : Balanced G) (uni : Unicycle s) :
    Bijective (fun i : Fin (Fintype.card E) => arc o s i.val) := by
  classical
  apply (Fintype.bijective_iff_surjective_and_card _).mpr; refine ⟨?_, Fintype.card_fin _⟩
  intro e
  have mem : e ∈ back o s (Fintype.card E) :=
    List.mem_toFinset.mp ((entire o s bal uni).symm ▸ mem_univ e)
  obtain ⟨i, hi, h⟩ := (mem_back ..).mp mem; exact ⟨⟨i, hi⟩, h⟩

/-- **Equality of edges at arbitrary times in a balanced unicycle.** With equal indegree
and outdegree at every vertex, two steps from a unicycle use the same edge exactly when
their times agree modulo the edge count.
This can distinguish returns to a vertex from
returns to a particular edge leaving that vertex.

Source: Holroyd et al., [§4, Lemma 4.9](https://arxiv.org/pdf/0801.3306v4#page=25), by periodicity and the distinct phases of directed edges. -/
public theorem arc_eq_iff (bal : Balanced G) (uni : Unicycle s) (i j : ℕ) :
    arc o s i = arc o s j ↔ i ≡ j [MOD Fintype.card E] := by
  let m := Fintype.card E; have pos : 0 < m := Fintype.card_pos_iff.mpr ⟨s.rotor s.chip⟩
  have per : IsPeriodicPt (step o) m s := return_state o s bal uni
  let phase (i : ℕ) : Fin m := ⟨i % m, Nat.mod_lt _ pos⟩
  have shift (i : ℕ) : arc o s (phase i).val = arc o s i :=
    congrArg (fun x : State G => o.next (x.rotor x.chip)) (per.iterate_mod_apply i)
  rw [← shift i, ← shift j]; exact ((phases o s bal uni).1.eq_iff).trans Fin.ext_iff

omit [Fintype E] in
/-- **Chronological chip walk.** Consecutive traversed edges meet head to tail. The source
of the first edge is the initial chip; in the Euler case the target of the last edge is the
initial chip as well. The length-$t$ trace is the list indexed by the first $t$ time steps.

Source: Holroyd et al., [§3, Definition 3.1 and §4, Lemma 4.9](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem itinerary (t : ℕ) : trace o s t = List.ofFn (fun i : Fin t => arc o s i.val) ∧
    G.src (arc o s 0) = s.chip ∧ ∀ i, G.tgt (arc o s i) = G.src (arc o s (i + 1)) := by
  exact ⟨rfl, from_arc o s 0, fun i => (to_arc o s i).trans (from_arc o s _).symm⟩

private abbrev leads (r : State G) (v w : V) := ∃ j : ℕ, (G.tgt ∘ r.rotor)^[j] v = w
omit [Fintype E] in
private lemma reroute (v : V) (h : leads s v s.chip) : leads (step o s) v (step o s).chip := by
  obtain ⟨j, h⟩ := h; induction j generalizing v with
  | zero => change v = s.chip at h; subst v; exact ⟨1, by simp [step]⟩
  | succ j ih =>
    by_cases eq : v = s.chip
    · subst v; exact ⟨1, by simp [step]⟩
    · obtain ⟨k, hk⟩ := ih (G.tgt (s.rotor v)) h; refine ⟨k + 1, ?_⟩
      rw [iterate_succ_apply]; change _^[k] (G.tgt (update s.rotor s.chip _ v)) = _
      rw [update_of_ne eq]; exact hk

omit [Fintype E] in
/-- **Routing preserves the unicycle condition.** After advancing one rotor the chip still
lies on the only directed cycle of the new rotor configuration. This does not use Eulerian
balance.

Source: Holroyd et al., [§3, Lemma 3.3, pp. 12–13](https://arxiv.org/pdf/0801.3306v4#page=12). -/
public theorem step_unicycle (uni : Unicycle s) : Unicycle (step o s) :=
  fun v => reroute o s v (uni v)

omit [Fintype E] in
private lemma trail_leads (t : ℕ) (v : V) (used : ∃ j < t, (atTime o s j).chip = v) :
    leads (atTime o s t) v (atTime o s t).chip := by
  induction t with
  | zero => simp at used
  | succ t ih =>
    rw [time_succ]; apply reroute; obtain ⟨j, hj, eq⟩ := used
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact ih ⟨j, lt, eq⟩
    · exact ⟨0, eq.symm⟩

/-- **Directed reachability from the chip.** Every vertex can be reached from the initial
chip along directed edges of the underlying multigraph, without regard to current rotors.
This is the half of strong connectivity needed to rule out recurrent states whose chip
never visits a separate part of the graph.

Source: Holroyd et al., [§3, Lemma 3.7 and Theorem 3.8, pp. 13–14](https://arxiv.org/pdf/0801.3306v4#page=14), for the strong-connectivity recurrence criterion. -/
@[expose] public def Accessible (s : State G) : Prop :=
  ∀ v, Relation.ReflTransGen (fun x y => ∃ e, G.src e = x ∧ G.tgt e = y) s.chip v
omit [Fintype E] in
private lemma positive_amount (p : E → V) (t : ℕ) (v : V) :
    0 < amount o s p t v ↔ ∃ e ∈ back o s t, p e = v := by
  simp [amount, List.length_filter_pos_iff]

omit [Fintype E] in
/-- **A positive return forces a unicycle on the accessible graph.** In a closed state
period every used rotor makes an integral number of full turns. Consequently the visited
vertices are closed under outgoing edges. When all vertices are accessible from the chip,
each was visited, and following last-used rotors leads to the final chip from every vertex.
This direction does not require balanced degrees.

Source: Holroyd et al., [§3, Lemma 3.7, pp. 13–14](https://arxiv.org/pdf/0801.3306v4#page=14), for necessity of the unicycle condition. -/
public theorem unicycle_of_return [Finite E] (access : Accessible s) {t : ℕ} (pos : 0 < t)
    (ret : atTime o s t = s) : Unicycle s := by
  classical
  let _ := Fintype.ofFinite E
  let used (v : V) := 0 < amount o s G.src t v
  have same (v) : amount o s G.src t v = amount o s G.tgt t v := by
    have h := flow o s t v; rw [ret] at h; exact Nat.add_right_cancel h
  have root : used s.chip :=
    (positive_amount ..).mpr ⟨arc o s 0, (mem_back ..).mpr ⟨0, pos, rfl⟩, from_arc o s 0⟩
  have cross {x y} (edge : ∃ e : E, G.src e = x ∧ G.tgt e = y) (u : used x) : used y := by
    obtain ⟨e, rfl, rfl⟩ := edge; let v := G.src e; let d := fiber G.src v
    have cyc : o.next.IsCycleOn (d : Set E) := by simpa [d, v, fiber] using o.cycle v
    have r : s.rotor v ∈ d := mem_filter.mpr ⟨mem_univ _, s.valid _⟩
    have h := rotor_at o s t v; rw [ret] at h; have dvd := (cyc.pow_apply_eq r).mp h.symm
    have le := Nat.le_of_dvd u dvd
    have ⟨j, lt, eq⟩ := cyc.exists_pow_eq
      (show o.next (s.rotor v) ∈ d from cyc.apply_mem_iff.mpr r)
      (show e ∈ d from mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have m := (used_iff o s t (v := v) (e := e) rfl).mpr ⟨j, lt.trans_le le, eq⟩
    change 0 < amount o s G.src t (G.tgt e); rw [same]; exact (positive_amount ..).mpr ⟨e, m, rfl⟩
  intro v; have reach := access v
  have visits : used v := by induction reach with
                             | refl => exact root
                             | tail _ e ih => exact cross e ih
  obtain ⟨e, me, src⟩ := (positive_amount ..).mp visits; obtain ⟨j, lt, hj⟩ := (mem_back ..).mp me
  have lead := trail_leads o s t v ⟨j, lt, (from_arc o s j).symm.trans (hj ▸ src)⟩
  rw [ret] at lead; exact lead

/-- **A complete Euler round recognizes a unicycle.** In a balanced graph the first
$|E|$ steps traverse all edge identities without repetition if and only if the initial
state is a unicycle. No accessibility promise is needed when checking the full trace:
exhaustion of the edges itself witnesses a departure from every vertex.

Source: Holroyd et al., [§4, Lemma 4.9 and the last-exit argument after it, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=26); the converse is derived from the recorded departures. -/
public theorem round_iff [DecidableEq E] (bal : Balanced G) :
    Unicycle s ↔ (trace o s (Fintype.card E)).Nodup ∧
      (trace o s (Fintype.card E)).toFinset = univ := by
  refine ⟨euler_tour o s bal, ?_⟩
  simp only [trace_eq_reverse, List.nodup_reverse, List.toFinset_reverse]; rintro ⟨nd, all⟩
  let k := Fintype.card E
  have mem (e : E) : e ∈ back o s k := List.mem_toFinset.mp (all.symm ▸ mem_univ _)
  have ret := restore o s bal nd mem
  intro v; obtain ⟨j, lt, eq⟩ := (mem_back ..).mp (mem (s.rotor v))
  have start := (from_arc o s j).symm.trans ((congrArg G.src eq).trans (s.valid v))
  have h := trail_leads o s k v ⟨j, lt, start⟩; rw [ret] at h; exact h

/-! ## Recurrent states on a finite directed graph -/
omit [Fintype E] in
private lemma to_old (v : V) (h : leads s v s.chip) : leads (step o s) v s.chip := by
  obtain ⟨j, h⟩ := h; induction j generalizing v with
  | zero => exact ⟨0, h⟩
  | succ j ih =>
    by_cases eq : v = s.chip
    · exact ⟨0, eq⟩
    · obtain ⟨k, hk⟩ := ih (G.tgt (s.rotor v)) h; refine ⟨k + 1, ?_⟩
      rw [iterate_succ_apply]; change _^[k] (G.tgt (update s.rotor s.chip _ v)) = _
      rw [update_of_ne eq]; exact hk
omit [Fintype E] in
private lemma prev_cycle (uni : Unicycle s) : s.chip ∈ periodicPts (G.tgt ∘ (step o s).rotor) := by
  obtain ⟨j, h⟩ := to_old o s (step o s).chip (uni _); refine ⟨j + 1, Nat.succ_pos _, ?_⟩
  change _^[j] (G.tgt ((step o s).rotor s.chip)) = s.chip; simpa [step] using h
omit [Fintype E] in
private lemma new_at : G.tgt ((step o s).rotor s.chip) = (step o s).chip := by simp [step]
omit [Fintype E] in
private lemma inject_unicycles : Set.InjOn (step o) {s : State G | Unicycle s} := by
  intro s hs t ht eq
  let f := G.tgt ∘ (step o t).rotor
  have sc := prev_cycle o s hs; rw [eq] at sc; have tc := prev_cycle o t ht
  have a := new_at o s; rw [eq] at a; have b := new_at o t
  have c : s.chip = t.chip := (bijOn_periodicPts (f := f)).injOn sc tc (a.trans b.symm)
  refine State.ext c (funext fun v => ?_); have r := congrArg (fun q : State G => q.rotor v) eq
  by_cases k : v = t.chip
  · subst v; simp only [step, c, update_self] at r; exact o.next.injective r
  · have j : v ≠ s.chip := c ▸ k; simpa [step, update_of_ne k, update_of_ne j] using r

private noncomputable instance stateFinite [Finite V] [Finite E] : Finite (State G) :=
  Finite.of_injective (fun s => (s.chip, s.rotor)) fun _ _ eq =>
    State.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)

omit [Fintype E] in
/-- **Rotor routing permutes the unicycles.** This statement holds even when degrees are
not balanced. In an image state the preceding chip is periodic for the new rotor map and
its successor is the new chip; a function is injective on its periodic vertices. Thus the
preceding chip, and then the preceding rotor setting, are uniquely determined.

Source: Holroyd et al., [§3, Lemma 3.4, p. 13](https://arxiv.org/pdf/0801.3306v4#page=13). -/
public theorem permutation [Finite V] [Finite E] :
    Bijective (fun s : {s : State G // Unicycle s} =>
       (⟨step o s.val, step_unicycle o s.val s.prop⟩ : {s : State G // Unicycle s})) := by
  rw [← Finite.injective_iff_bijective]; intro a b h
  exact Subtype.ext (inject_unicycles o a.prop b.prop (congrArg Subtype.val h))

omit [Fintype E] in
/-- **Unicycles recur without degree balance.** Every unicycle in a finite directed graph
returns in positive time. Its period need not be the edge count if incoming and outgoing
degrees differ.

Source: Holroyd et al., [§3, Corollary 3.5, p. 13](https://arxiv.org/pdf/0801.3306v4#page=13). -/
public theorem recurrent [Finite V] [Finite E] (uni : Unicycle s) : s ∈ periodicPts (step o) := by
  let f (s : {s : State G // Unicycle s}) :=
    (⟨step o s.val, step_unicycle o s.val s.prop⟩ : {s : State G // Unicycle s})
  have all := (injective_iff_periodicPts_eq_univ (f := f)).mp (permutation o).1
  have mem : (⟨s, uni⟩ : {s : State G // Unicycle s}) ∈ periodicPts f := all ▸ Set.mem_univ _
  obtain ⟨t, pos, ret⟩ := mem; refine ⟨t, pos, ?_⟩
  have semi : Semiconj (Subtype.val : {s : State G // Unicycle s} → _) f (step o) := fun _ => rfl
  exact (semi.iterate_right t _).symm.trans (congrArg Subtype.val ret)

omit [Fintype E] in
/-- **Accessible recurrent configurations are precisely the unicycles.** The general
recurrence classification needs no balance condition: the underlying graph is finite,
and all vertices are reachable from the initial chip (in particular this holds on a strongly
connected graph). In the Eulerian case the exact return period is separately identified.

Source: Holroyd et al., [§3, Theorem 3.8, p. 14](https://arxiv.org/pdf/0801.3306v4#page=14). -/
public theorem classification [Finite E] [Finite V] (access : Accessible s) :
    s ∈ periodicPts (step o) ↔ Unicycle s := by
  refine ⟨?_, recurrent o s⟩; rintro ⟨t, pos, per⟩; exact unicycle_of_return o s access pos per

/-! ## Finite checks and arbitrary observation windows -/

/-- **Finite check of the outgoing cyclic orders.** A permutation must preserve each
source and cycle through every edge from that source. Testing exponents smaller than the
number of edges suffices; this is a certificate on edge identities, not just color labels.

Source: Holroyd et al., [§3, p. 12, before Definition 3.1](https://arxiv.org/pdf/0801.3306v4#page=12); this check tests the prescribed cyclic order. -/
@[expose] public def orderCheck [DecidableEq E] (G : LabeledDigraph V E L) (f : Perm E) : Bool :=
  decide
    ((∀ e, G.src (f e) = G.src e) ∧ ∀ e e',
       G.src e = G.src e' → ∃ k : Fin (Fintype.card E), (f ^ k.val) e = e')

/-- **Correctness of the cyclic-order check.** The finite test is equivalent to acting
by a single cycle on each outgoing fiber, precisely the certificate needed to form an order.
Empty fibers impose no constraint on the permutation; states require a rotor in every fiber.

Source: Holroyd et al., [§3, p. 12, cyclic ordering of outgoing edges](https://arxiv.org/pdf/0801.3306v4#page=12). -/
public theorem orderCheck_spec [DecidableEq E] (G : LabeledDigraph V E L) (f : Perm E) :
    orderCheck G f = true ↔ ∀ v, f.IsCycleOn {e | G.src e = v} := by
  rw [orderCheck, decide_eq_true_eq]; constructor
  · rintro ⟨pres, hit⟩ v; constructor
    · refine ⟨fun e h => (pres e).trans h, f.injective.injOn, ?_⟩
      intro e h; refine ⟨f.symm e, ?_, f.apply_symm_apply _⟩
      change G.src (f.symm e) = v
      exact (pres (f.symm e)).symm.trans (by simpa using h)
    · intro e he e' he'; obtain ⟨k, eq⟩ := hit e e' ((show G.src e = v from he).trans he'.symm)
      exact ⟨(k.val : ℤ), by simpa using eq⟩
  · intro cyc; refine ⟨fun e => (cyc (G.src e)).apply_mem_iff.mpr rfl, ?_⟩; intro e e' same
    let d := fiber G.src (G.src e)
    have h : f.IsCycleOn (d : Set E) := by simpa [d, fiber] using cyc (G.src e)
    obtain ⟨k, lt, eq⟩ := h.exists_pow_eq (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (mem_filter.mpr ⟨mem_univ _, same.symm⟩)
    exact ⟨⟨k, lt.trans_le d.card_le_univ⟩, eq⟩

omit [Fintype E] in
/-- **Bounded rotor-path check for unicycles.** From each vertex, following the initial
rotors must reach the chip in strictly fewer steps than there are vertices. This test inspects
the rotor configuration itself; it does not simulate the rotor-router orbit.

Source: Holroyd et al., [§3, p. 12, unicycle definition](https://arxiv.org/pdf/0801.3306v4#page=12); the bound uses distinct vertices before the first hit. -/
@[expose] public def check [Fintype V] (s : State G) : Bool :=
  decide (∀ v, ∃ j : Fin (Fintype.card V), (G.tgt ∘ s.rotor)^[j.val] v = s.chip)

omit [Fintype E] in
/-- **Correctness of the unicycle check.** A shortest rotor path never repeats a vertex
before reaching the chip; hence a bound of one less than the graph order loses no unicycles.

Source: Holroyd et al., [§3, pp. 12–13](https://arxiv.org/pdf/0801.3306v4#page=12), for the unique-cycle functional digraph. -/
public theorem check_spec [Fintype V] : check s = true ↔ Unicycle s := by
  rw [check, decide_eq_true_eq]; constructor
  · intro h v; obtain ⟨i, hi⟩ := h v; exact ⟨i.val, hi⟩
  · intro h v; let f := G.tgt ∘ s.rotor; have ex := h v; let k := Nat.find ex
    have hit : f^[k] v = s.chip := Nat.find_spec ex
    have short {i j : ℕ} (hi : i < j) (hj : j ≤ k) : f^[i] v ≠ f^[j] v := by
      intro eq; apply Nat.find_min ex (m := k - j + i) (by omega); change f^[k - j + i] v = s.chip
      rw [iterate_add_apply, eq, ← iterate_add_apply, Nat.sub_add_cancel hj, hit]
    have inj : Injective (fun i : Fin (k + 1) => f^[i.val] v) := by
      intro i j eq; apply Fin.ext; rcases lt_trichotomy i.val j.val with lt | eq' | lt
      · exact (short lt (by omega) eq).elim
      · exact eq'
      · exact (short lt (by omega) eq.symm).elim
    have bound := Fintype.card_le_of_injective _ inj; rw [Fintype.card_fin] at bound
    exact ⟨⟨k, bound⟩, hit⟩

omit [Fintype E] in
private lemma trace_succ (k : ℕ) : trace o s (k + 1) = trace o s k ++ [arc o s k] :=
    by rw [trace_eq_reverse, trace_eq_reverse, back, List.reverse_cons]

private lemma next_block (bal : Balanced G) (uni : Unicycle s) (k : ℕ) :
    trace o s (Fintype.card E + k) = trace o s (Fintype.card E) ++ trace o s k := by
  induction k with
  | zero => simp [trace]
  | succ k ih =>
    rw [Nat.add_succ, trace_succ, ih, trace_succ, List.append_assoc,
      ← (arc_eq_iff o s bal uni (Fintype.card E + k) k).mpr (by simp [Nat.ModEq])]

/-- **Exact edge traffic over complete rounds plus a remainder.** For a unicycle on a
finite graph with equal indegree and outdegree at every vertex, count traversals from
time zero. Each edge occurs once per $|E|$-step round and once more exactly when its
phase lies in the remaining prefix, which may be empty.

Source: Holroyd et al., [§4, Lemma 4.9](https://arxiv.org/pdf/0801.3306v4#page=25), iterated; the formula records each edge rather than aggregated traffic. -/
public theorem traffic [DecidableEq E] (bal : Balanced G) (uni : Unicycle s) (rounds r : ℕ)
    (lt : r < Fintype.card E) (e : E) :
    (trace o s (rounds * Fintype.card E + r)).count e =
      rounds + if e ∈ trace o s r then 1 else 0 := by
  induction rounds with
  | zero =>
    have nd : (trace o s r).Nodup := by
      rw [trace_eq_reverse, List.nodup_reverse]; exact nodup o s bal uni lt.le
    by_cases mem : e ∈ trace o s r
    · simpa [mem] using (List.count_eq_one_of_mem (show (trace o s r).Nodup from nd) mem)
    · simp [mem, List.count_eq_zero_of_not_mem mem]
  | succ q ih =>
    rw [Nat.succ_mul, add_right_comm, add_comm (q * Fintype.card E + r), next_block o s bal uni,
      List.count_append, ih]
    have ⟨nd, full⟩ := euler_tour o s bal uni
    have mem : e ∈ trace o s (Fintype.card E) :=
      List.mem_toFinset.mp (full.symm ▸ mem_univ _)
    rw [List.count_eq_one_of_mem nd mem]; omega

end MetaMathlibExt.LabeledDigraph.Rotor
