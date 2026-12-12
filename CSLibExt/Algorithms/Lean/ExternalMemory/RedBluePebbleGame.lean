/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Parallel.Brent
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card

/-!
# The Hong–Kung red–blue pebble game

The red–blue pebble game models the data movement between a fast memory of `S` words (red
pebbles) and an unbounded slow memory (blue pebbles) while a computation DAG is evaluated. The
computation DAG is the `Dag` of `CSLibExt.Algorithms.Lean.Parallel.Brent`: the vertices are
`Fin n` and `preds v` lists the immediate predecessors of `v`. Hong and Kung designate the sets of
inputs and outputs of the DAG and assume them disjoint; here the *inputs* are the vertices with
no predecessor and the *outputs* are the vertices that are no vertex's predecessor, as on the
page, so a vertex with no neighbour is both.

A *configuration* says which vertices hold a red pebble and which hold a blue pebble. At the
start the inputs hold blue pebbles and no vertex holds a red one. A move is one of the four rules:

* **R1, input (read):** place a red pebble on a vertex that holds a blue pebble,
* **R2, output (write):** place a blue pebble on a vertex that holds a red pebble,
* **R3, compute:** place a red pebble on a vertex that is not an input, all of whose immediate
  predecessors hold red pebbles (inputs are not computed, as Section 3 of Hong–Kung requires; the
  printed rule R3 of Section 2 does not say so),
* **R4, delete:** remove a red or a blue pebble from a vertex,

and a move that places a red pebble is legal only when at most `S` vertices then hold a red
pebble. A *complete calculation* is a finite sequence of legal moves after which every output
vertex holds a blue pebble. Hong and Kung's complete calculation ends in the terminal
configuration, where only the outputs hold pebbles, all blue; the form here is equivalent for the
minimum I/O complexity, as deleting pebbles (rule R4) costs nothing: derived here. The I/O cost
is the number of moves of the rules R1 and R2, and the minimum I/O complexity `Q(G, S)` is the
least I/O cost of a complete calculation.

## Main definitions

* `Config`, `initial`, `Move`, `Step`, `Run`: configurations, the starting configuration, the
  four rules and legal sequences of moves.
* `IsComplete`, `ioCost`: complete calculations and their I/O cost.
* `minIO`: the minimum I/O complexity `Q(G, S)`, in `ℕ∞`, equal to `⊤` when `G` has no complete
  calculation with `S` red pebbles.
* `CapacityOK`: `S` exceeds every in-degree, the standing assumption of the page (not of
  Section 2 of Hong–Kung).

## Main results

* `card_red_le_of_run_initial`: at most `S` vertices hold a red pebble at every moment.
* `mem_blue_of_run`, `output_mem_of_isComplete`: a non-input output vertex gets its blue pebble
  from an output move.
* `Run.append`, `exists_complete`, `minIO_lt_top`: legal sequences compose, and when `S` exceeds
  every in-degree the DAG has a complete calculation, so `minIO` is a natural number.
* `minIO_le`: the cost of any complete calculation bounds `minIO`.

## Implementation notes

Recomputation is allowed: nothing in the rules forbids placing a red pebble again on a vertex that
was computed before. Placing a red pebble on a vertex that already holds one changes nothing; a
repeated R3 counts nothing and only a repeated R1 counts, as one I/O move. A configuration is a
pair of finite sets of vertices, so a vertex holds at most one pebble of each colour.

## References

* J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", Proceedings of the 13th
  Annual ACM Symposium on Theory of Computing (STOC '81), 1981, pp. 326–333,
  doi:10.1145/800076.802486, Section 2 (the rules and the definition of `Q`, p. 327).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGame

open Cslib.Algorithms.Lean.Parallel.Brent

variable {n : ℕ}

/-- An **input** vertex: one with no immediate predecessor (in-degree `0`). Hong and Kung
designate the inputs and the outputs of the DAG and assume the two sets disjoint; this file fixes
them as the sources and the sinks, as the page does, so an isolated vertex is both. -/
def IsInput (G : Dag n) (v : Fin n) : Prop :=
  G.preds v = []

instance (G : Dag n) : DecidablePred (IsInput G) := fun v =>
  inferInstanceAs (Decidable (G.preds v = []))

/-- An **output** vertex: one that is no vertex's immediate predecessor (out-degree `0`); see
`IsInput` for the relation to the designated sets of Hong and Kung. -/
def IsOutput (G : Dag n) (v : Fin n) : Prop :=
  ∀ w, v ∉ G.preds w

instance (G : Dag n) : DecidablePred (IsOutput G) := fun v =>
  inferInstanceAs (Decidable (∀ w, v ∉ G.preds w))

/-- The in-degree of a vertex: the number of its distinct immediate predecessors. -/
def inDegree (G : Dag n) (v : Fin n) : ℕ :=
  (G.preds v).toFinset.card

/-- The standing assumption of the page (not of Section 2 of Hong–Kung): the number `S` of red
pebbles is at least the maximum in-degree plus one, so that every vertex can be computed in fast
memory. -/
def CapacityOK (G : Dag n) (S : ℕ) : Prop :=
  ∀ v, inDegree G v + 1 ≤ S

instance (G : Dag n) (S : ℕ) : Decidable (CapacityOK G S) :=
  inferInstanceAs (Decidable (∀ v, inDegree G v + 1 ≤ S))

/-- A **configuration**: the vertices that hold a red pebble and the vertices that hold a blue
pebble. -/
structure Config (n : ℕ) where
  /-- The vertices holding a red pebble. -/
  red : Finset (Fin n)
  /-- The vertices holding a blue pebble. -/
  blue : Finset (Fin n)
  deriving DecidableEq

/-- The **starting configuration**: every input vertex holds a blue pebble and no other pebble is
on the DAG. -/
def initial (G : Dag n) : Config n :=
  ⟨∅, Finset.univ.filter (IsInput G)⟩

/-- The four rules of the game, at a vertex. -/
inductive Move (n : ℕ) where
  /-- R1, input (read): place a red pebble on a vertex holding a blue pebble. -/
  | input (v : Fin n)
  /-- R2, output (write): place a blue pebble on a vertex holding a red pebble. -/
  | output (v : Fin n)
  /-- R3, compute: place a red pebble on a non-input vertex (inputs are not computed, as Section 3
  of Hong–Kung requires) whose predecessors all hold red pebbles. -/
  | compute (v : Fin n)
  /-- R4, delete a red pebble. -/
  | deleteRed (v : Fin n)
  /-- R4, delete a blue pebble. -/
  | deleteBlue (v : Fin n)
  deriving DecidableEq

/-- A move of the rules R1 or R2 is an I/O move. -/
def Move.isIO {n : ℕ} : Move n → Bool
  | .input _ => true
  | .output _ => true
  | _ => false

/-- **Legal transitions** of the red–blue pebble game with `S` red pebbles on the DAG `G`: a
move takes a configuration to the next one. A move that places a red pebble is legal only if at
most `S` vertices hold a red pebble afterwards. -/
inductive Step (G : Dag n) (S : ℕ) : Move n → Config n → Config n → Prop where
  /-- R1. -/
  | input {c : Config n} {v : Fin n} (hv : v ∈ c.blue) (hS : (insert v c.red).card ≤ S) :
      Step G S (.input v) c ⟨insert v c.red, c.blue⟩
  /-- R2. -/
  | output {c : Config n} {v : Fin n} (hv : v ∈ c.red) :
      Step G S (.output v) c ⟨c.red, insert v c.blue⟩
  /-- R3. -/
  | compute {c : Config n} {v : Fin n} (hv : ¬ IsInput G v) (hp : ∀ u ∈ G.preds v, u ∈ c.red)
      (hS : (insert v c.red).card ≤ S) :
      Step G S (.compute v) c ⟨insert v c.red, c.blue⟩
  /-- R4, a red pebble. -/
  | deleteRed {c : Config n} {v : Fin n} (hv : v ∈ c.red) :
      Step G S (.deleteRed v) c ⟨c.red.erase v, c.blue⟩
  /-- R4, a blue pebble. -/
  | deleteBlue {c : Config n} {v : Fin n} (hv : v ∈ c.blue) :
      Step G S (.deleteBlue v) c ⟨c.red, c.blue.erase v⟩

/-- A finite sequence of moves, each legal in the configuration the previous ones produce. -/
inductive Run (G : Dag n) (S : ℕ) : List (Move n) → Config n → Config n → Prop where
  /-- No move. -/
  | nil {c : Config n} : Run G S [] c c
  /-- A legal move followed by a legal sequence. -/
  | cons {m : Move n} {ms : List (Move n)} {c c' c'' : Config n} (h : Step G S m c c')
      (hr : Run G S ms c' c'') : Run G S (m :: ms) c c''

/-- A **complete calculation**: a sequence of legal moves from the starting configuration to a
configuration in which every output vertex holds a blue pebble. Hong and Kung's complete
calculation ends in the terminal configuration, where only the outputs hold pebbles, all blue;
this form is equivalent for the minimum I/O complexity, since deleting pebbles costs nothing:
derived here. -/
def IsComplete (G : Dag n) (S : ℕ) (ms : List (Move n)) : Prop :=
  ∃ c, Run G S ms (initial G) c ∧ ∀ v, IsOutput G v → v ∈ c.blue

/-- The **I/O cost** of a sequence of moves: the number of moves of the rules R1 and R2. -/
def ioCost (ms : List (Move n)) : ℕ :=
  (ms.filter Move.isIO).length

/-- **The Hong–Kung red–blue pebble game: the minimum I/O complexity `Q(G, S)`.** The least I/O cost
of a complete calculation of `G` with `S` red pebbles, as an extended natural number: `⊤` when
there is no complete calculation (when `CapacityOK G S`, `exists_complete` shows there is one).

Source: J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", STOC '81 (1981),
Section 2, the definition of `Q`, p. 327. -/
noncomputable def minIO (G : Dag n) (S : ℕ) : ℕ∞ :=
  ⨅ (ms : List (Move n)) (_ : IsComplete G S ms), (ioCost ms : ℕ∞)

/-- The cost of a complete calculation bounds the minimum I/O complexity. -/
theorem minIO_le {G : Dag n} {S : ℕ} {ms : List (Move n)} (h : IsComplete G S ms) :
    minIO G S ≤ ioCost ms :=
  iInf₂_le ms h

/-! ### Sequences of moves -/

/-- Legal sequences of moves compose. -/
theorem Run.append {G : Dag n} {S : ℕ} {ms ms' : List (Move n)} {c c' c'' : Config n}
    (h : Run G S ms c c') (h' : Run G S ms' c' c'') : Run G S (ms ++ ms') c c'' := by
  induction h with
  | nil => simpa using h'
  | cons hs _ ih => exact .cons hs (ih h')

/-- Reading a list of blue-pebbled vertices into fast memory, when they all fit. -/
theorem run_input_list (G : Dag n) (S : ℕ) :
    ∀ (l : List (Fin n)) (c : Config n), (∀ u ∈ l, u ∈ c.blue) →
      (c.red ∪ l.toFinset).card ≤ S →
        Run G S (l.map Move.input) c ⟨c.red ∪ l.toFinset, c.blue⟩
  | [], c, _, _ => by simpa using Run.nil
  | u :: l, c, hb, hS => by
      have hsub : insert u c.red ⊆ c.red ∪ (u :: l).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_union, List.toFinset_cons] at hx ⊢
        tauto
      have h1 : Step G S (.input u) c ⟨insert u c.red, c.blue⟩ :=
        Step.input (hb u (by simp)) ((Finset.card_le_card hsub).trans hS)
      have heq : insert u c.red ∪ l.toFinset = c.red ∪ (u :: l).toFinset := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, List.toFinset_cons]
        tauto
      have h2 := run_input_list G S l ⟨insert u c.red, c.blue⟩
        (fun x hx => hb x (by simp [hx])) (by simpa [heq] using hS)
      simpa [heq] using Run.cons h1 h2

/-- Deleting the red pebbles of a list of distinct vertices. -/
theorem run_deleteRed_list (G : Dag n) (S : ℕ) :
    ∀ (l : List (Fin n)) (c : Config n), l.Nodup → (∀ x ∈ l, x ∈ c.red) →
      Run G S (l.map Move.deleteRed) c ⟨c.red \ l.toFinset, c.blue⟩
  | [], c, _, _ => by simpa using Run.nil
  | x :: l, c, hn, hr => by
      have h1 : Step G S (.deleteRed x) c ⟨c.red.erase x, c.blue⟩ :=
        Step.deleteRed (hr x (by simp))
      have hx : x ∉ l := (List.nodup_cons.1 hn).1
      have h2 := run_deleteRed_list G S l ⟨c.red.erase x, c.blue⟩ (List.nodup_cons.1 hn).2
        (fun y hy => Finset.mem_erase.2 ⟨fun h => hx (h ▸ hy), hr y (by simp [hy])⟩)
      have heq : c.red.erase x \ l.toFinset = c.red \ (x :: l).toFinset := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
        tauto
      simpa [heq] using Run.cons h1 h2

/-- **Existence of a complete calculation.** If the number `S` of red pebbles exceeds every
in-degree, the vertices can be computed one after the other, in the numbering order: read the
predecessors, compute the vertex, write it, and delete all red pebbles. -/
theorem exists_complete {G : Dag n} {S : ℕ} (h : CapacityOK G S) :
    ∃ ms, IsComplete G S ms := by
  have key : ∀ k, k ≤ n → ∃ (ms : List (Move n)) (c : Config n), Run G S ms (initial G) c ∧
      c.red = ∅ ∧ ∀ v : Fin n, (IsInput G v ∨ v.val < k) → v ∈ c.blue := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], initial G, Run.nil, rfl, ?_⟩
      rintro v (hv | hv)
      · simp [initial, hv]
      · omega
    | succ k ih =>
      intro hk
      obtain ⟨ms, ⟨r, b⟩, hr, hred, hblue⟩ := ih (by omega)
      simp only at hred
      subst hred
      let v : Fin n := ⟨k, by omega⟩
      by_cases hv : IsInput G v
      · refine ⟨ms, ⟨∅, b⟩, hr, rfl, fun w hw => ?_⟩
        rcases hw with hw | hw
        · exact hblue w (Or.inl hw)
        · by_cases hwk : w.val < k
          · exact hblue w (Or.inr hwk)
          · have : w = v := Fin.ext (by simp [v]; omega)
            subst this
            exact hblue v (Or.inl hv)
      · have hPb : ∀ u ∈ G.preds v, u ∈ b := fun u hu =>
          hblue u (Or.inr (G.topo v u hu))
        have hcard : (G.preds v).toFinset.card + 1 ≤ S := h v
        have h1 := run_input_list G S (G.preds v).toFinset.toList ⟨∅, b⟩
          (fun u hu => hPb u (by simpa using hu))
          (by simp only [Finset.empty_union, Finset.toList_toFinset]; omega)
        simp only [Finset.empty_union, Finset.toList_toFinset] at h1
        have hins : (insert v (G.preds v).toFinset).card ≤ S :=
          (Finset.card_insert_le _ _).trans hcard
        have h2 : Step G S (.compute v) ⟨(G.preds v).toFinset, b⟩
            ⟨insert v (G.preds v).toFinset, b⟩ :=
          Step.compute hv (fun u hu => by simpa using hu) hins
        have h3 : Step G S (.output v) ⟨insert v (G.preds v).toFinset, b⟩
            ⟨insert v (G.preds v).toFinset, insert v b⟩ :=
          Step.output (by simp)
        have h4 := run_deleteRed_list G S (insert v (G.preds v).toFinset).toList
          ⟨insert v (G.preds v).toFinset, insert v b⟩ (Finset.nodup_toList _)
          (fun x hx => by simpa using hx)
        simp only [Finset.toList_toFinset, Finset.sdiff_self] at h4
        refine ⟨ms ++ ((G.preds v).toFinset.toList.map Move.input ++
          [Move.compute v, Move.output v] ++
          (insert v (G.preds v).toFinset).toList.map Move.deleteRed), ⟨∅, insert v b⟩,
          hr.append (((h1.append (Run.cons h2 (Run.cons h3 Run.nil))).append (by simpa using h4))),
          rfl, fun w hw => ?_⟩
        rcases hw with hw | hw
        · exact Finset.mem_insert_of_mem (hblue w (Or.inl hw))
        · by_cases hwk : w.val < k
          · exact Finset.mem_insert_of_mem (hblue w (Or.inr hwk))
          · have : w = v := Fin.ext (by simp [v]; omega)
            subst this
            exact Finset.mem_insert_self _ _
  obtain ⟨ms, c, hr, -, hb⟩ := key n le_rfl
  exact ⟨ms, c, hr, fun v _ => hb v (Or.inr v.isLt)⟩

/-- When the capacity is large enough, the minimum I/O complexity is finite. -/
theorem minIO_lt_top {G : Dag n} {S : ℕ} (h : CapacityOK G S) : minIO G S < ⊤ := by
  obtain ⟨ms, hms⟩ := exists_complete h
  exact lt_of_le_of_lt (minIO_le hms) (ENat.natCast_lt_top _)

/-- A blue pebble that is on a vertex after a sequence of moves was there before or was placed by
an output move (rule R2) of the sequence. -/
theorem mem_blue_of_run {G : Dag n} {S : ℕ} {ms : List (Move n)} {c c' : Config n}
    (h : Run G S ms c c') {v : Fin n} (hv : v ∈ c'.blue) : v ∈ c.blue ∨ Move.output v ∈ ms := by
  induction h with
  | nil => exact Or.inl hv
  | cons hs _ ih =>
    rcases ih hv with h1 | h1
    · cases hs with
      | input => exact Or.inl h1
      | output =>
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact Or.inr (by simp)
        · exact Or.inl h1
      | compute => exact Or.inl h1
      | deleteRed => exact Or.inl h1
      | deleteBlue => exact Or.inl (Finset.mem_of_mem_erase h1)
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- A non-input output vertex gets its blue pebble from an output move: every complete
calculation contains one. -/
theorem output_mem_of_isComplete {G : Dag n} {S : ℕ} {ms : List (Move n)} (h : IsComplete G S ms)
    {v : Fin n} (hout : IsOutput G v) (hin : ¬ IsInput G v) : Move.output v ∈ ms := by
  obtain ⟨c, hr, hb⟩ := h
  rcases mem_blue_of_run hr (hb v hout) with h1 | h1
  · simp [initial, hin] at h1
  · exact h1

/-- **The capacity invariant.** Along a legal sequence of moves at most `S` vertices hold a red
pebble, provided that at most `S` did at the start; in particular from the starting
configuration. -/
theorem card_red_le_of_run {G : Dag n} {S : ℕ} {ms : List (Move n)} {c c' : Config n}
    (h : Run G S ms c c') (hc : c.red.card ≤ S) : c'.red.card ≤ S := by
  induction h with
  | nil => exact hc
  | cons hs _ ih =>
    apply ih
    cases hs with
    | input _ hS => exact hS
    | output => exact hc
    | compute _ _ hS => exact hS
    | deleteRed => exact (Finset.card_erase_le).trans hc
    | deleteBlue => exact hc

/-- From the starting configuration at most `S` vertices hold a red pebble at every moment. -/
theorem card_red_le_of_run_initial {G : Dag n} {S : ℕ} {ms : List (Move n)} {c : Config n}
    (h : Run G S ms (initial G) c) : c.red.card ≤ S :=
  card_red_le_of_run h (by simp [initial])

end Cslib.Algorithms.Lean.ExternalMemory.RedBluePebbleGame
