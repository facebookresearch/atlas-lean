/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Count
import Mathlib.Tactic.Abel

/-!
# Unicycles of the one-chip rotor-router walk

At vertex `v` the distinct outgoing arcs are the slots of `Fin (d v + 1)`, in that
cyclic order; the extra one rules out sinks. The target table may contain loops and
parallel arcs. Always turn the rotor **before** moving the chip. No assumption about
the rotor order other than being one cycle is needed.

`recurrent_iff` characterizes positive-time recurrence on strongly connected graphs.
`euler_tour` and `period_eq` give the sharply timed tour on a balanced graph. In a
prefix with no repeated arc, no noninitial chip vertex can exhaust its outgoing slots:
it would have received more arcs than its indegree. At a closed prefix, exhaustion
propagates backwards along the initial pointers. The unicycle condition then forces
every rotor to have turned fully before the first repeated arc.

Finally, marking one outgoing arc singles out one phase on each orbit. Erasing its
root rotor identifies the orbit with a directed tree oriented toward that root. The
bounded checker and backward step work on the actual states with ordinary imports.
-/
namespace RotorRouter
open Function Finset
open scoped Fin.NatCast
variable {V : Type*} (d : V → ℕ)

/-- **Labeled outgoing arcs.** Each slot in a vertex's cyclic rotor order names
one arc. Two slots with the same head still name different arcs.

Source: Holroyd, Levine, Mészáros, Peres, Propp and Wilson, [*Chip-Firing and Rotor-Routing on Directed Graphs*, §3, pp. 11–12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
public abbrev Arc := (v : V) × Fin (d v + 1)

/-- **Single-chip rotor state.** Record the chip vertex and the currently selected
outgoing slot at every vertex, including vertices not yet visited.

Source: Holroyd et al., [§3, pp. 11–12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
public abbrev State := V × ((v : V) → Fin (d v + 1))
variable {d} (head : (v : V) → Fin (d v + 1) → V)

/-- **Head of an indexed arc.** Its tail is the first projection of the label.

Source: Holroyd et al., [§3, pp. 11–12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
@[expose] public def target (e : Arc d) := head e.1 e.2

/-- **Functional digraph of the rotors.** This follows the currently selected
arc without advancing it, unlike the actual chip move.

Source: Holroyd et al., [§3, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
@[expose] public def pointer (s : State d) (v : V) := head v (s.2 v)

/-- **Unicycle with the chip on the cycle.** Every vertex reaches the chip along
current pointers. In a finite functional graph this is equivalent to having a single
directed cycle with the chip on it; just having one cycle is not enough.

Source: Holroyd et al., [definition preceding Lemma 3.3, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
@[expose] public def Unicycle (s : State d) := ∀ x, ∃ n : ℕ, (pointer head s)^[n] x = s.1

/-- **The arc about to be traversed.** Taking the successor modulo the local
degree wraps the last slot around to the first, also for a singleton slot.

Source: Holroyd et al., [§3, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12), rotor-router operation. -/
@[expose] public def nextArc (s : State d) : Arc d := ⟨s.1, s.2 s.1 + 1⟩

/-- **Advance then move.** Change only the chip vertex's rotor and move the chip
along the newly selected arc. This is a function on *all* states.

Source: Holroyd et al., [§3, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
@[expose] public def step [DecidableEq V] (s : State d) : State d :=
  (target head (nextArc s), update s.2 s.1 (s.2 s.1 + 1))
private abbrev Hits (f : V → V) (x y : V) := ∃ n : ℕ, f^[n] x = y
private lemma hit_self (f : V → V) (x : V) : Hits f x x := ⟨0, rfl⟩
private lemma hit_append {f : V → V} {x y : V} (h : Hits f x y) : Hits f x (f y) := by
  obtain ⟨n, hn⟩ := h; exact ⟨n + 1, by rw [iterate_succ_apply', hn]⟩
private lemma retarget {f g : V → V} {x t : V} (agree : ∀ v, v ≠ t → g v = f v) (h :
    Hits f x t) : Hits g x t := by
  obtain ⟨n, hn⟩ := h; induction n generalizing x with
  | zero => exact ⟨0, hn⟩
  | succ n ih =>
    by_cases eq : x = t
    · exact ⟨0, eq⟩
    · obtain ⟨m, hm⟩ := ih (x := f x) hn; exact ⟨m + 1, by rw [iterate_succ_apply, agree x eq, hm]⟩
variable [DecidableEq V]
private lemma keep (s : State d) {v : V} (ne : v ≠ s.1) : pointer head
    (step head s) v = pointer head s v := by
  simp [pointer, step, update_of_ne ne]
private lemma moved (s : State d) : pointer head (step head s) s.1 = (step head s).1 := by
  simp [pointer, step, target, nextArc]
private lemma persist {s : State d} {v : V} (h : Hits (pointer head s) v s.1) : Hits
    (pointer head (step head s)) v (step head s).1 := by
  rw [← moved]; apply hit_append; exact retarget (fun _ ne => keep head s ne) h

/-- **Unicycles are invariant under a step.** Cutting the old chip's outgoing
pointer leaves all other vertices directed toward it. Changing that pointer then
puts the chip at the next vertex of the new cycle.

Source: Holroyd et al., [Lemma 3.3, pp. 12–13](https://arxiv.org/pdf/0801.3306v4#page=12). -/
public theorem step_unicycle {s : State d} (u : Unicycle head s) : Unicycle head (step head s) :=
    fun v => persist head (u v)
omit [DecidableEq V] in
private lemma periodic_of_all {f : V → V} {r : V} (all : ∀ v, Hits f v r) : r ∈ periodicPts f := by
  obtain ⟨n, hn⟩ := all (f r)
  exact mk_mem_periodicPts (Nat.succ_pos n) (show f^[n + 1] r = r from hn)
private lemma predecessor_periodic (s : State d) (u : Unicycle head s) : s.1 ∈ periodicPts
    (pointer head (step head s)) :=
  periodic_of_all (fun v => retarget (fun _ ne => keep head s ne) (u v))
private lemma unique_pre {s t : State d} (hs : Unicycle head s) (ht : Unicycle head t) (eq :
    step head s = step head t) : s = t := by
  have per := predecessor_periodic head s hs; have per' := predecessor_periodic head t ht
  rw [← eq] at per'
  have chip : s.1 = t.1 := (bijOn_periodicPts (pointer head (step head s))).injOn per per'
    (by rw [moved head s, eq, moved head t])
  obtain ⟨x, r⟩ := s; obtain ⟨y, q⟩ := t; change x = y at chip; subst y
  have rot := congrArg Prod.snd eq; suffices r = q by rw [this]
  funext v; have h := congrFun rot v; by_cases vx : v = x
  · subst v; simpa [step] using h
  · simpa [step, update_of_ne vx] using h

/-- **Rotor routing permutes the unicycles.** The old chip is the unique cyclic
predecessor of the new chip. Knowing it recovers the old rotor by one backward turn.
Thus the dynamics is invertible on unicycles, though not on all states.

Source: Holroyd et al., [Lemma 3.4, p. 13](https://arxiv.org/pdf/0801.3306v4#page=13). -/
public noncomputable def permutation [Finite V] : Equiv.Perm {s // Unicycle head s} := by
  classical
  let _ := Fintype.ofFinite V
  let f (s : {s // Unicycle head s}) : {s // Unicycle head s} :=
    ⟨step head s.val, step_unicycle head s.prop⟩
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp (fun a b e => Subtype.ext
    (unique_pre head a.prop b.prop (congrArg Subtype.val e))))

/-- **Unicycles return to their starting state.** Finiteness and injectivity give
a positive return time without requiring balanced degrees.

Source: Holroyd et al., [Corollary 3.5, p. 13](https://arxiv.org/pdf/0801.3306v4#page=13). -/
public theorem recurrent_of_unicycle [Finite V] {s : State d} (u : Unicycle head s) :
    s ∈ periodicPts (step head) := by
  classical
  let _ := Fintype.ofFinite V
  let p := permutation head; let x : {s // Unicycle head s} := ⟨s, u⟩
  have h : Semiconj Subtype.val p (step head) := fun _ => rfl
  obtain ⟨n, pos, back⟩ := p.injective.mem_periodicPts x
  exact ⟨n, pos, show (step head)^[n] s = s from (h.iterate_right n x).symm.trans
    (congrArg Subtype.val back)⟩

/-- **Chronological arc trace.** Entry `t` is the labeled arc traversed on step
`t`, starting at time zero. Its target is the chip vertex at the next time.

Source: Holroyd et al., [Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
@[expose] public def trace (s : State d) : ℕ → List (Arc d)
  | 0 => []
  | n + 1 => trace s n ++ [nextArc ((step head)^[n] s)]

/-- **Departure odometer.** Count the chip's departures from a specified vertex
in the first `n` steps, including the initial chip's departure if `n` is positive.

Source: Holroyd et al., [proof of Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
@[expose] public def departures (s : State d) (n : ℕ) (v : V) :=
    ((trace head s n).map Sigma.fst).count v

/-- **Arrival odometer.** Count the arrivals along actual arc labels, not just
the number of different neighbors that sent the chip.

Source: Holroyd et al., [proof of Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
@[expose] public def arrivals (s : State d) (n : ℕ) (v : V) := ((trace head s n).map
    (target head)).count v
private lemma dep_succ (s : State d) (n : ℕ) (v : V) : departures head s
    (n + 1) v = departures head s n v + if ((step head)^[n] s).1 = v then 1 else 0 := by
  by_cases eq : ((step head)^[n] s).1 = v <;>
    simp [departures, trace, nextArc, List.count_append, eq]
private lemma arr_succ (s : State d) (n : ℕ) (v : V) : arrivals head s
    (n + 1) v = arrivals head s n v + if ((step head)^[n + 1] s).1 = v then 1 else 0 := by
  by_cases eq : target head (nextArc ((step head)^[n] s)) = v <;>
    simp [arrivals, trace, step, iterate_succ_apply', List.count_append, eq]

/-- **Conservation of the single chip.** Start occupancy plus arrivals equals
end occupancy plus departures, vertex by vertex and at every prefix of the trace.

Source: Holroyd et al., [proof of Lemma 4.9, p. 25](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem conservation (s : State d) (n : ℕ) (v : V) :
    arrivals head s n v + (if s.1 = v then 1 else 0) =
      departures head s n v + (if ((step head)^[n] s).1 = v then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [arr_succ, dep_succ]; omega

/-- **Rotor position from the odometer.** The rotor has advanced by its vertex's
number of departures modulo its degree, even when other vertices' moves intervene.

Source: Holroyd et al., [§3, p. 12 and Lemma 4.9, p. 25](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem rotor_at (s : State d) (n : ℕ) (v : V) :
    ((step head)^[n] s).2 v = s.2 v + (departures head s n v : Fin (d v + 1)) := by
  induction n with
  | zero => simp [departures, trace]
  | succ n ih =>
    rw [dep_succ, iterate_succ_apply']; by_cases eq : ((step head)^[n] s).1 = v
    · subst v; simp [step, ih, add_assoc]
    · simp [step, update_of_ne (Ne.symm eq), eq, ih]


private abbrev turn {m : ℕ} (r : Fin (m + 1)) (j : ℕ) := r + (j : Fin (m + 1)) + 1
private lemma next_as (s : State d) (n : ℕ) : nextArc ((step head)^[n] s) =
    ⟨((step head)^[n] s).1, turn (s.2 ((step head)^[n] s).1) (departures head s n
      ((step head)^[n] s).1)⟩ := by
  unfold nextArc; rw [rotor_at]
private lemma slot_mem (s : State d) (n : ℕ) (v : V) (i : Fin (d v + 1)) :
    Sigma.mk v i ∈ trace head s n ↔ ∃ j < departures head s n v, turn (s.2 v) j = i := by
  induction n with
  | zero => simp [trace, departures]
  | succ n ih =>
    rw [trace, List.mem_append, List.mem_singleton, ih, next_as, dep_succ]
    by_cases eq : ((step head)^[n] s).1 = v
    · subst v; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; constructor
      · rintro (⟨j, jl, h⟩ | h); · exact ⟨j, by omega, h⟩
        exact ⟨_, Nat.lt_succ_self _, h.symm⟩
      · rintro ⟨j, jl, h⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp jl with old | rfl
        · exact Or.inl ⟨j, old, h⟩
        · exact Or.inr h.symm
    · simp only [eq, ite_false, Nat.add_zero]
      exact or_iff_left (fun h => eq (congrArg Sigma.fst h).symm)
private lemma covered {s : State d} {n : ℕ} {v : V} (full : d v + 1 ≤ departures head s n v) (i :
    Fin (d v + 1)) :
    Sigma.mk v i ∈ trace head s n := by
  let j : Fin (d v + 1) := i - s.2 v - 1
  apply (slot_mem head s n v i).mpr; refine ⟨j.val, j.isLt.trans_le full, ?_⟩
  change s.2 v + (j.val : Fin (d v + 1)) + 1 = i
  rw [show (j.val : Fin (d v + 1)) = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]; dsimp [j]; abel
private lemma last_slot {s : State d} {n : ℕ} {v : V} (m : Sigma.mk v (s.2 v) ∈ trace head s n) :
    d v + 1 ≤ departures head s n v := by
  obtain ⟨j, jl, h⟩ := (slot_mem head ..).mp m
  have zero : ((j + 1 : ℕ) : Fin (d v + 1)) = 0 := by
    apply add_left_cancel (a := s.2 v)
    simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc, add_zero] using h
  have dvd := Fin.natCast_eq_zero.mp zero; have := Nat.le_of_dvd (Nat.succ_pos j) dvd; omega
private lemma fresh {s : State d} {n : ℕ} (h : departures head s n ((step head)^[n] s).1 < d
    ((step head)^[n] s).1 + 1) :
    nextArc ((step head)^[n] s) ∉ trace head s n := by
  rw [next_as]; intro m; obtain ⟨j, jl, eq⟩ := (slot_mem head ..).mp m
  let v := ((step head)^[n] s).1; let k := departures head s n v
  have e : (j : Fin (d v + 1)) = (k : Fin (d v + 1)) := add_left_cancel (add_right_cancel eq)
  have jh : j < d v + 1 := jl.trans h; have t := congrArg Fin.val e
  change j % (d v + 1) = k % (d v + 1) at t
  rw [Nat.mod_eq_of_lt jh, Nat.mod_eq_of_lt h] at t; exact (Nat.ne_of_lt jl) t
private lemma count_image {A : Type*} (l : List A) (f : A → V) (v : V) :
    (l.map f).count v = (l.filter (fun e => decide (f e = v))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : f a = v
    · subst v; simp [ih]
    · simp [h, ih]
private lemma trace_length (s : State d) (n : ℕ) : (trace head s n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [trace, ih]
private lemma arrived {s : State d} {n : ℕ} {v : V} (e : Arc d) (m : e ∈ trace head s n) (toV :
    target head e = v) : 0 < arrivals head s n v := by
  rw [arrivals, count_image]; apply List.length_pos_of_mem (a := e); simp [m, toV]
private lemma visited_hit {s : State d} (n : ℕ) (v : V) (visited : 0 < departures head s n v) :
    Hits (pointer head ((step head)^[n] s)) v ((step head)^[n] s).1 := by
  induction n with
  | zero => simp [departures, trace] at visited
  | succ n ih =>
    rw [dep_succ] at visited; rw [iterate_succ_apply']; apply persist
    by_cases eq : ((step head)^[n] s).1 = v
    · subst v; exact hit_self ..
    · apply ih; simpa [eq] using visited
private lemma visited_start (s : State d) {n : ℕ} (pos : 0 < n) : 0 < departures head s n s.1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dep_succ]; by_cases z : n = 0
    · subst n; simp
    · have := ih (by omega); omega

/-- **Strong connectivity in terms of actual outgoing arcs.** Starting at any
vertex, reach any other by a finite sequence of available arc labels, independently
of the present rotor positions.

Source: Holroyd et al., [Lemma 3.7 and Theorem 3.8, pp. 13–14](https://arxiv.org/pdf/0801.3306v4#page=14). -/
@[expose] public def Strong := ∀ x y : V, Relation.ReflTransGen (fun v u => ∃ i, head v i = u) x y

/-- **Recurrent states are exactly unicycles.** On a finite strongly connected
sink-free directed multigraph, a one-chip state returns at a positive time exactly
when its rotors have a unique directed cycle and the chip lies on it. This direction
does not assume the Eulerian balance condition.

Source: Holroyd et al., [Theorem 3.8, pp. 13–14](https://arxiv.org/pdf/0801.3306v4#page=14). -/
public theorem recurrent_iff [Finite V] (sc : Strong head) (s : State d) :
    s ∈ periodicPts (step head) ↔ Unicycle head s := by
  refine ⟨?_, recurrent_of_unicycle head⟩; rintro ⟨n, pos, back⟩
  change (step head)^[n] s = s at back
  have all (v : V) : 0 < departures head s n v := by
    have p := sc s.1 v; induction p with
    | refl => exact visited_start head s pos
    | @tail u v p arc ih =>
      obtain ⟨i, rfl⟩ := arc; have same := rotor_at head s n u; rw [back] at same
      have zero : (departures head s n u : Fin (d u + 1)) = 0 := add_left_cancel (a :=
        s.2 u) (by simpa using same.symm)
      have full := Nat.le_of_dvd ih (Fin.natCast_eq_zero.mp zero)
      have seen := arrived head ⟨u, i⟩ (covered head full i) rfl
      change 0 < arrivals head s n (head u i) at seen
      have bal := conservation head s n (head u i); rw [back] at bal; omega
  intro v; have h := visited_hit head n v (all v); rwa [back] at h

/-- **Eulerian balance, counting multiplicities.** The number of labeled arcs
entering each vertex equals its number of outgoing slots. A loop contributes once
to each side. Connectivity will follow from the initial unicycle when needed.

Source: Holroyd et al., [Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
@[expose] public def Balanced [Fintype V] := ∀ v : V, (univ.filter (fun e :
    Arc d => target head e = v)).card = d v + 1
private lemma arrivals_set {s : State d} {n : ℕ} (nd : (trace head s n).Nodup) (v : V) :
    arrivals head s n v =
    ((trace head s n).toFinset.filter (fun e => target head e = v)).card := by
  rw [arrivals, count_image]; let l := trace head s n
  have eq : (l.filter (fun e => decide (target head e = v))).toFinset =
    l.toFinset.filter (fun e => target head e = v) := by
    ext e; simp
  rw [← eq, List.toFinset_card_of_nodup (nd.filter _)]
private lemma incoming [Fintype V] (bal : Balanced head) {s : State d} {n : ℕ} (nd :
    (trace head s n).Nodup) (v : V) :
    arrivals head s n v ≤ d v + 1 ∧ (d v + 1 ≤ arrivals head s n v → ∀ e, target head e = v →
      e ∈ trace head s n) := by
  rw [arrivals_set head nd, ← bal v]; let P (e : Arc d) := target head e = v
  have sub : (trace head s n).toFinset.filter P ⊆ univ.filter P :=
    filter_subset_filter _ (subset_univ _)
  refine ⟨card_le_card sub, ?_⟩; intro le e h; have eq := eq_of_subset_of_card_le sub le
  have m := eq ▸ (mem_filter.mpr ⟨mem_univ e, h⟩ : e ∈ univ.filter P)
  exact List.mem_toFinset.mp (mem_filter.mp m).1
-- When the current chip would repeat an arc, the walk is already closed and complete.
private lemma exhausted [Fintype V] (bal : Balanced head) {s : State d} (u : Unicycle head s)
    {n : ℕ} (nd : (trace head s n).Nodup)
    (full : d ((step head)^[n] s).1 + 1 ≤ departures head s n ((step head)^[n] s).1) :
    ((step head)^[n] s).1 = s.1 ∧ ∀ v, d v + 1 ≤ departures head s n v := by
  let z := ((step head)^[n] s).1
  have stop : z = s.1 := by
    by_contra ne; have con := conservation head s n z; have up := (incoming head bal nd z).1
    change _ + (if s.1 = z then 1 else 0) = departures head s n z + (if z = z then 1 else 0) at con
    simp [Ne.symm ne] at con; change d z + 1 ≤ departures head s n z at full; omega
  refine ⟨stop, ?_⟩
  -- A full vertex has received every incoming arc. An initial pointer that arrives
  -- there has thus been used, and it is the last slot of its own first full turn.
  have back {v : V} (h : d (pointer head s v) + 1 ≤
    departures head s n (pointer head s v)) : d v + 1 ≤ departures head s n v := by
    let x := pointer head s v
    have con := conservation head s n x; rw [show ((step head)^[n] s).1 = s.1 from stop] at con
    have arr : d x + 1 ≤ arrivals head s n x := by
      change d x + 1 ≤ departures head s n x at h; omega
    exact last_slot head ((incoming head bal nd x).2 arr ⟨v, s.2 v⟩ rfl)
  intro v; obtain ⟨k, path⟩ := u v
  have prop (k : ℕ) (v : V) (h : d ((pointer head s)^[k] v) + 1 ≤
    departures head s n ((pointer head s)^[k] v)) : d v + 1 ≤ departures head s n v := by
    induction k generalizing v with | zero => exact h | succ k ih => exact back (ih _ h)
  exact prop k v (by rw [path, ← stop]; exact full)


section Euler
variable [Fintype V]
private abbrev size := Fintype.card (Arc d)
private lemma all_lower {s : State d} {n : ℕ} (all : ∀ v, d v + 1 ≤ departures head s n v) :
    size (d := d) ≤ n := by
  have uni : (trace head s n).toFinset = univ := eq_univ_of_forall (fun ⟨v,
    i⟩ => List.mem_toFinset.mpr (covered head (all v) i))
  have le := (trace head s n).toFinset_card_le; rwa [uni, card_univ, trace_length] at le
private lemma no_repeat (bal : Balanced head) {s : State d} (u : Unicycle head s) {n : ℕ} (le :
    n ≤ size (d := d)) :
    (trace head s n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    have old := ih (by omega)
    have small : departures head s n ((step head)^[n] s).1 < d ((step head)^[n] s).1 + 1 := by
      by_contra! shortage; have h := all_lower head (exhausted head bal u old shortage).2; omega
    rw [trace, List.nodup_append]
    exact ⟨old, by simp, by simpa using (fun a (am : a ∈ trace head s n) (eq : a =
      nextArc ((step head)^[n] s)) => fresh head small (eq ▸ am))⟩
private lemma all_arcs (bal : Balanced head) {s : State d} (u : Unicycle head s) :
    (trace head s (size (d := d))).toFinset = univ := by
  apply eq_univ_of_card
  rw [List.toFinset_card_of_nodup (no_repeat head bal u le_rfl), trace_length]
omit [Fintype V] in
private lemma departures_set (s : State d) (n : ℕ) (nd : (trace head s n).Nodup) (v : V) :
    departures head s n v=
    ((trace head s n).toFinset.filter (fun e => e.1 = v)).card := by
  rw [departures, count_image]; let l := trace head s n
  have eq : (l.filter (fun e => decide (e.1 = v))).toFinset = l.toFinset.filter (fun e => e.1 =
    v) := by
    ext e; simp
  rw [← eq, List.toFinset_card_of_nodup (nd.filter _)]
private lemma degree_card (v : V) : (univ.filter (fun e : Arc d => e.1 = v)).card = d v + 1 := by
  have eq : univ.filter (fun e : Arc d => e.1 = v) =
    univ.image (fun i : Fin (d v + 1) => Sigma.mk v i) := by
    ext ⟨x, i⟩; simp only [mem_filter, mem_univ, true_and, mem_image]; constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨j, h⟩; exact (congrArg Sigma.fst h).symm
  rw [eq, card_image_of_injective _ (sigma_mk_injective ..), card_univ, Fintype.card_fin]

/-- **Euler tour and return after one turn at every vertex.** From any unicycle
on a finite balanced digraph with `m` labeled arcs, the first `m` moves traverse
each arc exactly once, the departure odometer at `v` is its outdegree, and the
entire final chip-and-rotor state equals the initial state.

Source: Holroyd et al., [Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem euler_tour (bal : Balanced head) {s : State d} (u : Unicycle head s) :
    let m := Fintype.card (Arc d)
    (∀ e : Arc d, (trace head s m).count e = 1) ∧
      (∀ v, departures head s m v = d v + 1) ∧ (step head)^[m] s = s := by
  dsimp only
  have nd := no_repeat head bal u (n := size (d := d)) le_rfl; have all := all_arcs head bal u
  have dep (v : V) : departures head s (size (d := d)) v = d v + 1 := by
    rw [departures_set head s (size (d := d)) nd, all, degree_card]
  have arr (v : V) : arrivals head s (size (d := d)) v = d v + 1 := by
    rw [arrivals_set head nd, all, bal v]
  refine ⟨fun e => (List.nodup_iff_count_eq_one.mp nd) e (List.mem_toFinset.mp
    (all ▸ mem_univ e)), dep, Prod.ext ?_ ?_⟩
  · have eq := conservation head s (size (d := d)) s.1
    rw [dep, arr] at eq
    by_contra ne; simp only [ite_true, ite_false, ne, Nat.add_zero] at eq; omega
  · funext v; rw [rotor_at, dep, Fin.natCast_self, add_zero]

/-- **The least positive period of a balanced unicycle is the arc count.** Start in a
unicycle on a finite graph with equal indegree and outdegree at each vertex. A return of the
chip alone need not restore the rotors; the first return of the full state takes one Euler tour.

Source: Holroyd et al., [Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25); sharpness of the period follows from the labeled tour. -/
public theorem period_eq (bal : Balanced head) {s : State d} (u : Unicycle head s) :
    minimalPeriod (step head) s = Fintype.card (Arc d) := by
  let m := Fintype.card (Arc d); let k := minimalPeriod (step head) s
  have ret : IsPeriodicPt (step head) m s := (euler_tour head bal u).2.2
  let _ : Nonempty (Arc d) := ⟨nextArc s⟩; have pos : 0 < m := Fintype.card_pos
  have le : k ≤ m := ret.minimalPeriod_le pos; have kp : 0 < k := ret.minimalPeriod_pos pos
  have back : (step head)^[k] s = s := isPeriodicPt_minimalPeriod ..
  have eq := rotor_at head s k s.1; rw [back] at eq
  have zero : (departures head s k s.1 : Fin (d s.1 + 1)) = 0 := add_left_cancel (a :=
    s.2 s.1) (by simpa using eq.symm)
  have full := Nat.le_of_dvd (visited_start head s kp) (Fin.natCast_eq_zero.mp zero)
  have all := (exhausted head bal u (no_repeat head bal u le) (by rw [back]; exact full)).2
  exact le.antisymm (all_lower head all)

/-- **All return times.** A number of updates restores a unicycle on a balanced
graph exactly when it is divisible by the total number of arcs.

Source: Holroyd et al., [Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25), using its exact-period consequence. -/
public theorem return_iff (bal : Balanced head) {s : State d} (u : Unicycle head s) (n : ℕ) :
    (step head)^[n] s = s ↔ Fintype.card (Arc d) ∣ n := by
  change IsPeriodicPt _ _ _ ↔ _; rw [isPeriodicPt_iff_minimalPeriod_dvd, period_eq head bal u]
omit [Fintype V] in
private lemma range_trace (s : State d) (n : ℕ) : trace head s n = (List.range n).map
    (fun j => nextArc ((step head)^[j] s)) := by
  induction n with | zero => rfl | succ n ih => simp [trace, ih, List.range_succ]

/-- **Time-to-arc bijection for the tour.** Indexing the first tour by residues
`0,…,m−1` identifies its time indices with all the graph's *labeled* arcs.

Source: Holroyd et al., [Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public noncomputable def tourEquiv (bal : Balanced head) (s : State d) (u : Unicycle head s) :
    Fin (Fintype.card (Arc d)) ≃ Arc d := by
  let f (i : Fin (Fintype.card (Arc d))) := nextArc ((step head)^[i.val] s)
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_surjective_and_card _).mpr; refine ⟨?_, by simp⟩
  intro e
  have m : e ∈ trace head s (size (d := d)) := List.mem_toFinset.mp
    (all_arcs head bal u ▸ mem_univ e)
  rw [range_trace] at m
  obtain ⟨k, km, eq⟩ := List.mem_map.mp m; exact ⟨⟨k, List.mem_range.mp km⟩, eq⟩

/-- **The tour bijection reads the live step.** Its value is the next arc in the
actual iterated state, not an arbitrary witness that two finite types have equal size.

Source: Holroyd et al., [Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem tourEquiv_apply (bal : Balanced head) (s : State d) (u : Unicycle head s) (i :
    Fin (Fintype.card (Arc d))) :
    tourEquiv head bal s u i = nextArc ((step head)^[i.val] s) := by rfl

/-- **Consecutive tour arcs meet, including at wraparound.** The head of the arc
at time `i` is the tail at its cyclic successor. Together with the time-to-arc
bijection this is a closed directed Euler tour, not merely a permutation of labels.

Source: Holroyd et al., [Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
public theorem tour_consecutive (bal : Balanced head) (s : State d) (u : Unicycle head s)
    (i : Fin (Fintype.card (Arc d))) : target head (tourEquiv head bal s u i) =
      (tourEquiv head bal s u (finRotate _ i)).1 := by
  let m := Fintype.card (Arc d)
  let _ := i.neZero
  have rot : (finRotate m i).val = (i.val + 1) % m := by
    rw [finRotate_apply, Fin.val_add]; change (i.val + (1 % m)) % m = _; rw [Nat.add_mod_mod]
  rw [tourEquiv_apply, tourEquiv_apply]
  change (step head ((step head)^[i.val] s)).1 = ((step head)^[(finRotate m i).val] s).1
  rw [← iterate_succ_apply' (step head) i.val s, rot]
  have h := iterate_mod_minimalPeriod_eq (f := step head) (x := s) (n := i.val + 1)
  rw [period_eq head bal u] at h; exact congrArg Prod.fst h.symm
end Euler


omit [DecidableEq V] in
private lemma hit_trans {f : V → V} {x y z} (h : Hits f x y) (g : Hits f y z) : Hits f x z := by
  obtain ⟨i, hi⟩ := h; obtain ⟨j, hj⟩ := g; exact ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩
omit [DecidableEq V] in
private lemma eventual [Finite V] (f : V → V) (x : V) : ∃ n, f^[n] x ∈ periodicPts f := by
  obtain ⟨i, j, eq, ne⟩ : ∃ i j : ℕ, f^[i] x = f^[j] x ∧ i ≠ j := by
    simpa [Injective] using not_injective_infinite_finite (fun n : ℕ => f^[n] x)
  have aux {i j : ℕ} (lt : i < j) (h : f^[i] x = f^[j] x) : f^[i] x ∈ periodicPts f :=
    mk_mem_periodicPts (Nat.sub_pos_of_lt lt) (by
      change f^[j - i] (f^[i] x) = _
      rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, h])
  rcases lt_or_gt_of_ne ne with lt | lt; · exact ⟨i, aux lt eq⟩
  exact ⟨j, aux lt eq.symm⟩

omit [DecidableEq V] in
/-- **The unique directed cycle really contains the chip.** The chip lies on a
periodic orbit of the *pointer* function, and every other periodic vertex belongs to
that same cycle. This characterizes the reach-the-chip definition of a unicycle.

Source: Holroyd et al., [definition preceding Lemma 3.3, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12). -/
public theorem unicycle_iff_one_cycle [Finite V] (s : State d) : Unicycle head s ↔
    s.1 ∈ periodicPts (pointer head s) ∧
    ∀ v ∈ periodicPts (pointer head s), periodicOrbit (pointer head s) v =
      periodicOrbit (pointer head s) s.1 := by
  let f := pointer head s
  constructor
  · intro u
    refine ⟨periodic_of_all u, ?_⟩
    intro v p; obtain ⟨i, hi⟩ := u v; rw [← hi]; exact (periodicOrbit_apply_iterate_eq p i).symm
  · rintro ⟨cy, all⟩ v; obtain ⟨i, hi⟩ := eventual f v
    have m := self_mem_periodicOrbit cy; rw [← all _ hi] at m
    exact hit_trans (f := f) ⟨i, rfl⟩ ((mem_periodicOrbit_iff hi).mp m)
omit [DecidableEq V] in
private lemma bounded_hit [Fintype V] (f : V → V) {x y : V} (hit : Hits f x y) :
    ∃ n < Fintype.card V, f^[n] x = y := by
  classical
  let n := Nat.find hit; have endp : f^[n] x = y := Nat.find_spec hit
  have minimal {t : ℕ} (h : f^[t] x = y) : n ≤ t := Nat.find_min' hit h
  let g (i : Fin (n + 1)) := f^[i.val] x
  have diff {i j : Fin (n + 1)} (lt : i < j) (eq : g i = g j) : False := by
    have h : f^[n - j.val + i.val] x = y := by
      rw [iterate_add_apply, show f^[i.val] x = f^[j.val] x from
        eq, ← iterate_add_apply, Nat.sub_add_cancel (by omega)]
      exact endp
    have := minimal h; change i.val < j.val at lt; omega
  have inj : Injective g := by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | lt
    · exact (diff lt eq).elim
    · exact same
    · exact (diff lt eq.symm).elim
  have le := Fintype.card_le_of_injective g inj; rw [Fintype.card_fin] at le; exact ⟨n, le, endp⟩

/-- **A bounded unicycle test.** Follow the current pointers from every start for
at most `|V|−1` edges and test whether each trajectory hits the chip. This detects a
trapped cycle that does not contain the chip, without simulating rotor-router time.

Source: Holroyd et al., [§3, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12); the finite checker is derived here. -/
@[expose] public def check [Fintype V] (s : State d) := decide (∀ v : V, ∃ n ∈ range
    (Fintype.card V), (pointer head s)^[n] v = s.1)

/-- **Certified unicycle recognition.** The finite checker accepts precisely the
states with the chip on the unique rotor cycle, with no balance assumption.

Source: Holroyd et al., [§3, p. 12](https://arxiv.org/pdf/0801.3306v4#page=12); completeness of the bound is proved here. -/
public theorem check_iff [Fintype V] (s : State d) : check head s = true ↔ Unicycle head s := by
  simp only [check, decide_eq_true_eq, mem_range]
  exact ⟨fun h v => let ⟨i, _, hi⟩ := h v; ⟨i, hi⟩, fun h v => bounded_hit _ (h v)⟩
private lemma at_time {s : State d} (u : Unicycle head s) (n : ℕ) : Unicycle head
    ((step head)^[n] s) := by
  induction n with
  | zero => exact u
  | succ n ih => rw [iterate_succ_apply']; exact step_unicycle head ih

/-- **Every orbit eventually reaches a unicycle.** On a finite strongly connected
sink-free graph, all transient rotor states enter the recurrent class of unicycles,
not necessarily the same orbit as every other start.

Source: Holroyd et al., [Theorem 3.8, pp. 13–14](https://arxiv.org/pdf/0801.3306v4#page=14), and finiteness of the state space. -/
public theorem eventually_unicycle [Finite V] (sc : Strong head) (s : State d) :
    ∃ n, Unicycle head ((step head)^[n] s) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨n, h⟩ := eventual (step head) s; exact ⟨n, (recurrent_iff head sc _).mp h⟩

/-- **In-arborescences oriented toward a root.** Specify one outgoing labeled arc
at every nonroot vertex and none at the root. In the reachability test the root is
made absorbing. This allows loops and parallel arcs in the input, not a loop in the tree.

Source: Holroyd et al., [Lemma 3.3 and Corollary 4.10, pp. 13, 26](https://arxiv.org/pdf/0801.3306v4#page=26), deleting the cycle edge leaving the chip. -/
@[expose] public def TreesAt (r : V) := {t : (v : {v : V // v ≠ r}) → Fin (d v.val + 1) //
  ∀ v, ∃ n : ℕ, (fun x => if h : x = r then r else head x (t ⟨x, h⟩))^[n] v = r}
private def slotFill (e : Arc d) (t : TreesAt head e.1) (v : V) : Fin (d v + 1) :=
  if h : v = e.1 then h ▸ (e.2 - 1) else t.val ⟨v, h⟩
private lemma slot_root (e : Arc d) (t : TreesAt head e.1) : slotFill head e t e.1 = e.2 - 1 := by
  simp [slotFill]
private def mark (e : Arc d) (t : TreesAt head e.1) : State d := (e.1, slotFill head e t)
private def Slice (e : Arc d) := {s : State d // Unicycle head s ∧ nextArc s = e}
private def markedTrees (e : Arc d) : Slice head e ≃ TreesAt head e.1 where
  toFun s := ⟨fun v => s.val.2 v.val, fun v => by
    have root : s.val.1 = e.1 := congrArg Sigma.fst s.prop.2
    exact retarget (fun x ne => by simp [ne, pointer]) (root ▸ s.prop.1 v)⟩
  invFun t := ⟨mark head e t, by
    refine ⟨fun v => retarget (fun x ne => ?_) (t.prop v), ?_⟩
    · change x ≠ e.1 at ne; simp [mark, pointer, slotFill, ne]
    · cases e with | mk r i =>
        apply congrArg (Sigma.mk r)
        exact (congrArg (· + (1 : Fin (d r + 1))) (slot_root head ⟨r, i⟩ t)).trans
          (sub_add_cancel i 1)⟩
  left_inv s := by
    obtain ⟨⟨r, q⟩, u, h⟩ := s
    obtain ⟨x, i⟩ := e; change (⟨r, q r + 1⟩ : Arc d) = ⟨x, i⟩ at h
    cases h; apply Subtype.ext; refine Prod.ext (by rfl) ?_; funext v; by_cases eq : v = r
    · subst v; simp [mark, slotFill, add_sub_cancel_right]
    · simp [mark, slotFill, eq]
  right_inv t := by apply Subtype.ext; funext v; simp [mark, slotFill, v.prop]

/-- **Rotor orbits as actual state cycles.** This type identifies cyclic shifts of
the same trajectory. Its elements are the periodic state cycles of unicycles, not
Euler tours for a variable system of rotor orders.

Source: Holroyd et al., [Figure 7, p. 15 and Lemma 4.9, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=25). -/
@[expose] public def Orbits := {C : Cycle (State d) // ∃ s :
    State d, Unicycle head s ∧ periodicOrbit (step head) s = C}
private noncomputable def sliceOrbits [Fintype V] (bal : Balanced head) (e : Arc d) :
    Slice head e ≃ Orbits head := by
  let g (s : Slice head e) : Orbits head := ⟨periodicOrbit (step head) s.val, s.val, s.prop.1, rfl⟩
  apply Equiv.ofBijective g; constructor
  · rintro ⟨s, us, es⟩ ⟨t, ut, et⟩ eq
    have c : periodicOrbit (step head) s = periodicOrbit (step head) t := congrArg Subtype.val eq
    have periodic := recurrent_of_unicycle head us
    have tm := self_mem_periodicOrbit (recurrent_of_unicycle head ut); rw [← c] at tm
    obtain ⟨i, hi⟩ := (mem_periodicOrbit_iff periodic).mp tm
    let m := Fintype.card (Arc d)
    let _ : Nonempty (Arc d) := ⟨e⟩; have mp : 0 < m := Fintype.card_pos
    let j : Fin m := ⟨i % m, Nat.mod_lt _ mp⟩; let z : Fin m := ⟨0, mp⟩
    have hj : (step head)^[j.val] s = t := by
      have h := iterate_mod_minimalPeriod_eq (f := step head) (x := s) (n := i)
      rw [period_eq head bal us] at h; exact h.trans hi
    have same : tourEquiv head bal s us j = tourEquiv head bal s us z := by
      rw [tourEquiv_apply, tourEquiv_apply, hj]; exact et.trans es.symm
    have je := (tourEquiv head bal s us).injective same; rw [je] at hj; exact Subtype.ext hj
  · rintro ⟨C, s, u, rfl⟩; let i := (tourEquiv head bal s u).symm e; let t := (step head)^[i.val] s
    have atE : nextArc t = e := by
      rw [← tourEquiv_apply head bal s u i]; exact (tourEquiv head bal s u).apply_symm_apply e
    exact ⟨⟨t, at_time head u i.val, atE⟩, Subtype.ext (periodicOrbit_apply_iterate_eq
      (recurrent_of_unicycle head u) i.val)⟩

/-- **One unicycle orbit per rooted in-arborescence on a balanced graph.** Fix the rotor
orders on a finite digraph with equal indegree and outdegree at each vertex, and mark any
outgoing arc of the root. Every unicycle orbit traverses that arc at exactly one phase.
At that phase erase the root rotor; the other rotor arcs form a tree pointing
to the root. Conversely fill the root slot with the predecessor of the marked arc.

Source: Holroyd et al., [Figure 7, p. 15 and Corollary 4.10, p. 26](https://arxiv.org/pdf/0801.3306v4#page=26); this is the fixed-order orbit transversal, not the BEST enumeration over all cyclic orders. -/
public noncomputable def orbitTreeEquiv [Fintype V] (bal : Balanced head) (e : Arc d) :
    Orbits head ≃ TreesAt head e.1 :=
  (sliceOrbits head bal e).symm.trans (markedTrees head e)

/-- **Root independence of the directed tree count on balanced graphs.** With
the rotor orders fixed, every root's in-arborescences count the same unicycle orbits.
No factorial for permuting outgoing edges enters this count.

Source: Holroyd et al., [Lemma 4.9 and Corollary 4.10, pp. 25–26](https://arxiv.org/pdf/0801.3306v4#page=26); count via the fixed-order transversal. -/
public theorem tree_count_eq [Fintype V] (bal : Balanced head) (x y : V) : Nat.card
    (TreesAt head x) = Nat.card (TreesAt head y) :=
  Nat.card_congr ((orbitTreeEquiv head bal ⟨x, 0⟩).symm.trans (orbitTreeEquiv head bal ⟨y, 0⟩))


/-- **Forward action of the unicycle permutation.** The permutation moves the
actual chip and rotor state by one update; invertibility does not replace the dynamics.

Source: Holroyd et al., [Lemma 3.4, p. 13](https://arxiv.org/pdf/0801.3306v4#page=13). -/
public theorem permutation_apply [Finite V] (s : {s // Unicycle head s}) :
    (permutation head s).val = step head s.val := by rfl

/-- **Unicycles on a balanced graph split into an orbit and a marked arc.** In a finite
balanced digraph with fixed rotor orders, specifying a unicycle orbit and the labeled arc
about to be traversed singles out one state. On an unbalanced graph the same marked arc
can occur at several phases of the same orbit.

Source: Holroyd et al., [Figure 7 and Lemma 4.9, pp. 15, 25–26](https://arxiv.org/pdf/0801.3306v4#page=25); the product follows by marking a traversal time. -/
public noncomputable def phaseEquiv [Fintype V] (bal : Balanced head) :
    {s // Unicycle head s} ≃ Arc d × Orbits head := by
  let f (x : {s // Unicycle head s}) := nextArc x.val
  let e (a : Arc d) : {x // f x = a} ≃ Slice head a := {
    toFun := fun x => ⟨x.val.val, x.val.prop, x.prop⟩
    invFun := fun x => ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight (fun a => (e a).trans
    (sliceOrbits head bal a))).trans (Equiv.sigmaEquivProd _ _))

/-- **Count unicycle states on a finite balanced graph.** Fix the cyclic orders and a
root. The number of unicycle states is the arc count times the number of labeled
in-arborescences pointing to that root. In particular a graph with no such tree has no unicycle.

Source: Holroyd et al., [Figure 7, p. 15 and Corollary 4.10, p. 26](https://arxiv.org/pdf/0801.3306v4#page=26); combine the marked-arc transversal with the period theorem. -/
public theorem unicycle_count [Fintype V] (bal : Balanced head) (r : V) :
    Nat.card {s // Unicycle head s}=Fintype.card (Arc d) * Nat.card (TreesAt head r) := by
  rw [Nat.card_congr (phaseEquiv head bal), Nat.card_prod, Nat.card_congr (orbitTreeEquiv head bal
    ⟨r, 0⟩), Nat.card_eq_fintype_card]

/-- **Rewind a unicycle, or reject a nonunicycle.** First verify the
state. Starting at the chip, follow its cycle until the next pointer comes back to the
chip; move back to that predecessor and turn only its rotor one slot backward. There
are at most `|V|` possible predecessor positions to inspect.

Source: Holroyd et al., [proof of Lemma 3.4, p. 13](https://arxiv.org/pdf/0801.3306v4#page=13); the bounded inverse and rejection check are derived here. -/
@[expose] public def rewind? [Fintype V] (s : State d) : Option (State d) :=
  if check head s then
    let f := pointer head s
    ((List.range (Fintype.card V)).find? fun n => decide (f (f^[n] s.1) = s.1)).map fun n =>
      let x := f^[n] s.1
      (x, update s.2 x (s.2 x - 1))
  else none

/-- **The computed inverse undoes a forward step.** On unicycles the rotor chosen
by the bounded reconstruction is the old chip's rotor, including when the chip used
a loop.

Source: Holroyd et al., [Lemma 3.4, p. 13](https://arxiv.org/pdf/0801.3306v4#page=13). -/
public theorem rewind_step [Fintype V] {s : State d} (u : Unicycle head s) : rewind? head
    (step head s) = some s := by
  let t := step head s; let f := pointer head t
  have ok := (check_iff head t).mpr (step_unicycle head u)
  have reaches := retarget (fun _ ne => keep head s ne) (u t.1)
  obtain ⟨i, small, h⟩ := bounded_hit f reaches
  let pred (n : ℕ) := decide (f (f^[n] t.1) = t.1)
  have witness : pred i = true := decide_eq_true (h ▸ moved head s)
  change rewind? head t = some s
  unfold rewind?; rw [ok]; simp only [ite_true]
  change ((List.range (Fintype.card V)).find? pred).map _ = _
  cases found : (List.range (Fintype.card V)).find? pred with
  | none => exact ((List.find?_eq_none.mp found) i (List.mem_range.mpr small) witness).elim
  | some n =>
    have pa := predecessor_periodic head s u
    obtain ⟨k, pk, periodic⟩ := periodic_of_all (step_unicycle head u)
    have pb : f^[n] t.1 ∈ periodicPts f := ⟨k, pk, periodic.apply_iterate n⟩
    have hit : f (f^[n] t.1) = t.1 := of_decide_eq_true (show pred n = true from
      List.find?_some found)
    have xeq := (bijOn_periodicPts f).injOn pb pa (hit.trans (moved head s).symm)
    apply congrArg some; change (f^[n] t.1, update t.2 (f^[n] t.1) (t.2 (f^[n] t.1) - 1)) = s
    rw [xeq]; refine Prod.ext (by rfl) ?_; funext v
    by_cases eq : v = s.1
    · subst v; simp [t, step]
    · simp [t, step, update_of_ne eq]

/-- **Exact domain and result of rewinding.** A witness returned by the inverse
is a unicycle whose forward move gives the input. Conversely every such predecessor
is returned. No spurious preimage is accepted at a nonunicycle.

Source: Holroyd et al., [Lemma 3.4, p. 13](https://arxiv.org/pdf/0801.3306v4#page=13), permutation on unicycles. -/
public theorem rewind_iff [Fintype V] (t s : State d) :
    rewind? head t = some s ↔ Unicycle head s ∧ step head s = t := by
  constructor
  · intro h; have u : Unicycle head t := by
      by_contra no
      have off : check head t = false := Bool.eq_false_iff.mpr (fun yes => no
        ((check_iff head t).mp yes))
      simp [rewind?, off] at h
    obtain ⟨x, hx⟩ := (permutation head).surjective ⟨t, u⟩
    have eq : step head x.val = t := congrArg Subtype.val hx
    have same := rewind_step head x.prop; rw [eq, h] at same; have sx := Option.some.inj same
    exact sx ▸ ⟨x.prop, eq⟩
  · rintro ⟨u, rfl⟩; exact rewind_step head u

end RotorRouter
