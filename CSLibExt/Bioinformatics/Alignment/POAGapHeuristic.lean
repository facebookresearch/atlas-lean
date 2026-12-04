/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.RelatesInSteps
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Minimum remaining gap cost for partial order alignment

Van Dijk et al., [Fast and exact gap-affine partial order alignment with POASTA](https://doi.org/10.1093/bioinformatics/btae757),
§§2.1–2.3, Definitions 1–2 and Lemma 1. We treat the linear-cost model. The query is indexed
from zero: a cursor `i` has already consumed `i` letters. A graph edge entering the sink consumes
no letter on either side. Subtracting one from a positive edge distance therefore counts character
nodes, but subtracting one from the *zero* distance at the sink would give `-1` in signed
arithmetic. At the sink one must instead count just the unconsumed query letters.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Alignment.POAGapHeuristic

open Relation

variable {V α : Type*} {m : ℕ}

/-- A character-labeled DAG with distinct sentinels: no edge enters `start` and no edge leaves
`sink`. Neither sentinel's label is read. Reachability from start to sink is a separate
hypothesis for existence of a complete alignment, not a field of this graph. -/
structure POAGraph (V α : Type*) where
  /-- The underlying directed graph. -/
  graph : Digraph V
  /-- No vertex has a positive-length directed walk back to itself. -/
  acyclic : graph.IsAcyclic
  /-- The initial sentinel, occupied before any graph letter has been consumed. -/
  start : V
  /-- The terminal sentinel, whose incoming edge has zero alignment cost. -/
  sink : V
  /-- The initial and terminal sentinels are distinct vertices. -/
  start_ne_sink : start ≠ sink
  /-- No edge enters the initial sentinel, so it cannot be aligned as a character. -/
  start_no_in : ∀ u, ¬graph.Adj u start
  /-- No edge leaves the terminal sentinel. -/
  sink_no_out : ∀ w, ¬graph.Adj sink w
  /-- The letter read on entering a nonterminal vertex; the value at the sink is ignored. -/
  label : V → α

/-- Linear costs in a coefficient type `K` with zero and an order: both the mismatch penalty
and the per-gap penalty must be nonnegative. Matches and termination cost zero (§2.1). -/
structure CostParams (K : Type*) [Zero K] [LE K] where
  /-- Cost charged for each unequal aligned letter pair. -/
  mismatchCost : K
  /-- Cost charged for each inserted or deleted letter. -/
  gapCost : K
  /-- The mismatch penalty is nonnegative. -/
  mismatch_nonneg : 0 ≤ mismatchCost
  /-- The per-gap penalty is nonnegative. -/
  gap_nonneg : 0 ≤ gapCost

variable {K : Type*} [Semiring K] [PartialOrder K]

/-- The four character operations in §2.1, and the uncharged edge into the terminal sentinel. -/
inductive Edit where
  | matchLetter | mismatch | insertion | deletion | finish
  deriving DecidableEq

/-- A legal move for a graph `G` and a length-`m` query `Q`:

* `matchLetter` and `mismatch` move `(u, i) → (v, i + 1)` along an edge `u → v` with
  `v ≠ G.sink` and `hi : i < m`. `matchLetter` requires `G.label v = Q ⟨i, hi⟩`;
  `mismatch` requires `G.label v ≠ Q ⟨i, hi⟩`.
* `insertion` moves `(u, i) → (u, i + 1)` at any vertex `u`, including the sink, when `i < m`.
* `deletion` moves `(u, i) → (v, i)` along an edge `u → v` with `v ≠ G.sink` and `i ≤ m`.
* `finish` moves `(u, i) → (G.sink, i)` along an edge `u → G.sink` when `i ≤ m`. -/
inductive AlignStep (G : POAGraph V α) (Q : Fin m → α) : Edit → V × ℕ → V × ℕ → Prop where
  | matchLetter {u v i} (e : G.graph.Adj u v) (hv : v ≠ G.sink) (hi : i < m)
      (same : G.label v = Q ⟨i, hi⟩) : AlignStep G Q .matchLetter (u, i) (v, i + 1)
  | mismatch {u v i} (e : G.graph.Adj u v) (hv : v ≠ G.sink) (hi : i < m)
      (diff : G.label v ≠ Q ⟨i, hi⟩) : AlignStep G Q .mismatch (u, i) (v, i + 1)
  | insertion {u i} (hi : i < m) : AlignStep G Q .insertion (u, i) (u, i + 1)
  | deletion {u v i} (e : G.graph.Adj u v) (hv : v ≠ G.sink) (hi : i ≤ m) :
      AlignStep G Q .deletion (u, i) (v, i)
  | finish {u i} (e : G.graph.Adj u G.sink) (hi : i ≤ m) :
      AlignStep G Q .finish (u, i) (G.sink, i)

/-- For `G` and a length-`m` query `Q`, a finite sequence of legal alignment steps with the
specified endpoints, including the empty path at any state with cursor at most `m`. -/
inductive AlignPath (G : POAGraph V α) (Q : Fin m → α) : V × ℕ → V × ℕ → Type _ where
  | nil {s} (valid : s.2 ≤ m) : AlignPath G Q s s
  | cons {s t z op} (step : AlignStep G Q op s t) (rest : AlignPath G Q t z) : AlignPath G Q s z

variable {G : POAGraph V α} {Q : Fin m → α} {s t : V × ℕ}

/-- On any legal path and for any natural weight per edit, sum those weights over its steps. -/
def AlignPath.tally (f : Edit → ℕ) : {s t : V × ℕ} → AlignPath G Q s t → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (op := op) _ p => f op + p.tally f

/-- On any alignment path, count the steps consuming only a query letter. -/
def AlignPath.insertions (p : AlignPath G Q s t) : ℕ :=
  p.tally fun op => if op = .insertion then 1 else 0

/-- On any alignment path, count the steps consuming only a graph letter. -/
def AlignPath.deletions (p : AlignPath G Q s t) : ℕ :=
  p.tally fun op => if op = .deletion then 1 else 0

/-- On any alignment path, count every insertion and every deletion once. -/
def AlignPath.indelCount (p : AlignPath G Q s t) : ℕ := p.insertions + p.deletions

/-- On any alignment path, count the unequal letter pairs aligned by mismatch edges. -/
def AlignPath.mismatchCount (p : AlignPath G Q s t) : ℕ :=
  p.tally fun op => if op = .mismatch then 1 else 0

/-- On any alignment path, count traversed graph character nodes, not insertions or the sink. -/
def AlignPath.graphSteps (p : AlignPath G Q s t) : ℕ :=
  p.tally fun op => match op with
    | .matchLetter | .mismatch | .deletion => 1
    | .insertion | .finish => 0

/-- For a path and nonnegative costs in a partially ordered semiring `K`, its linear cost is
the mismatch count times the mismatch cost plus the indel count times the gap cost. -/
def AlignPath.pathCost (p : AlignPath G Q s t) (c : CostParams K) : K :=
  p.mismatchCount * c.mismatchCost + p.indelCount * c.gapCost

private theorem balance (p : AlignPath G Q s t) :
    s.2 + p.graphSteps + p.insertions = t.2 + p.deletions := by
  induction p with
  | nil => simp [AlignPath.graphSteps, AlignPath.insertions, AlignPath.deletions, AlignPath.tally]
  | cons e _ ih =>
    cases e <;> simp_all [AlignPath.graphSteps, AlignPath.insertions, AlignPath.deletions,
      AlignPath.tally] <;> omega

/-- For any completion from `(v,i)` to `(G.sink,m)` of a length-`m` query, character steps plus
insertions equal `m - i` plus deletions: the uncharged sentinel edge contributes to neither side. -/
theorem AlignPath.conservation {v : V} {i : ℕ} (p : AlignPath G Q (v, i) (G.sink, m)) :
    p.graphSteps + p.insertions = m - i + p.deletions := by
  have h := balance p
  change i + p.graphSteps + p.insertions = m + p.deletions at h
  have valid : ∀ {s t : V × ℕ}, AlignPath G Q s t → s.2 ≤ m := by
    intro s t p
    cases p with
    | nil h => exact h
    | cons e _ => cases e <;> simp <;> omega
  have hi : i ≤ m := valid p
  omega

/-- For any completion of a length-`m` query from `(v,i)`, the absolute distance between its
number of graph letters and `m-i` is bounded by its total number of insertions and deletions. -/
theorem AlignPath.dist_le_indelCount {v : V} {i : ℕ} (p : AlignPath G Q (v, i) (G.sink, m)) :
    Nat.dist p.graphSteps (m - i) ≤ p.indelCount := by
  have := p.conservation
  unfold Nat.dist indelCount
  omega

private theorem zero_tally_of_sink (p : AlignPath G Q s t) (hs : s.1 = G.sink)
    (f : Edit → ℕ) (hi : f .insertion = 0) : p.tally f = 0 := by
  induction p with
  | nil => rfl
  | cons e _ ih =>
    cases e with
    | insertion => simpa [AlignPath.tally, hi] using ih hs
    | _ e =>
      dsimp only at hs
      exact (G.sink_no_out _ (hs ▸ e)).elim

/-- Every completion starting at `(G.sink,i)` of a length-`m` query has zero graph steps,
zero deletions, zero mismatches, and exactly `m - i` insertions: no edge leaves the sink. -/
theorem AlignPath.at_sink {i : ℕ} (p : AlignPath G Q (G.sink, i) (G.sink, m)) :
    p.graphSteps = 0 ∧ p.deletions = 0 ∧ p.mismatchCount = 0 ∧ p.insertions = m - i := by
  have hg : p.graphSteps = 0 := zero_tally_of_sink p rfl _ rfl
  have hd : p.deletions = 0 := zero_tally_of_sink p rfl _ rfl
  have hx : p.mismatchCount = 0 := zero_tally_of_sink p rfl _ rfl
  exact ⟨hg, hd, hx, by simpa [hg, hd] using p.conservation⟩

/-- Let `l = m - i` be the remaining query length in natural (truncated) subtraction, so `l = 0`
when `i > m`. At the sink the estimate is `l`. Elsewhere it is `l - b` if `b < l`, otherwise
`a - l` if `l < a`, and otherwise `0` (§2.2, Def. 1). If `a > b` and both tests hold, the
excess `l - b` takes precedence. -/
def minRemainingIndels (G : POAGraph V α) [DecidableEq V] (v : V) (i m a b : ℕ) : ℕ :=
  if v = G.sink then m - i else if b < m - i then m - i - b else if m - i < a then a - (m - i)
    else 0

/-- Given decidable vertex equality and nonnegative penalties in a partially ordered semiring
`K`, the heuristic is the remaining indel estimate times the gap cost (§2.2, Def. 2). -/
def gapHeuristic (G : POAGraph V α) [DecidableEq V] (c : CostParams K) (v : V) (i m a b : ℕ) : K :=
  minRemainingIndels G v i m a b * c.gapCost

/-- At `(G.sink,m)` the gap heuristic is zero for every `m`, every `a,b`, and all nonnegative
mismatch and gap costs in a partially ordered semiring, independently of the bounds. -/
@[simp] theorem gapHeuristic_goal [DecidableEq V] (c : CostParams K) (m a b : ℕ) :
    gapHeuristic G c G.sink m m a b = 0 := by simp [gapHeuristic, minRemainingIndels]

/-- For any completion `p` from `(v,i)` of a length-`m` query in `G`, assuming decidable vertex
equality and `a ≤ p.graphSteps ≤ b` when `v ≠ G.sink`, the estimate is at most `p.indelCount`.
No character bounds are required at the sink. -/
theorem minRemainingIndels_le [DecidableEq V] {v : V} {i a b : ℕ}
    (p : AlignPath G Q (v, i) (G.sink, m)) (bounds : v ≠ G.sink → a ≤ p.graphSteps ∧
      p.graphSteps ≤ b) : minRemainingIndels G v i m a b ≤ p.indelCount := by
  have hd := p.dist_le_indelCount
  unfold Nat.dist at hd
  by_cases hv : v = G.sink
  · subst v
    have hz := p.at_sink.1
    simp [minRemainingIndels]
    omega
  · obtain ⟨_, _⟩ := bounds hv
    simp only [minRemainingIndels, ite_eq_right hv]
    split <;> (try split) <;> omega

/-- Admissibility (§2.2, Lemma 1): for any completion `p` from `(v,i)` of a length-`m` query
in `G` with decidable vertex equality, if `a ≤ p.graphSteps ≤ b` when `v ≠ G.sink`, then the
heuristic never exceeds `p.pathCost c`. Match cost is zero and both penalties are nonnegative
in an ordered semiring, in particular in `ℝ`. -/
theorem gapHeuristic_le_pathCost [IsOrderedRing K] [DecidableEq V] (c : CostParams K)
    {v : V} {i a b : ℕ}
    (p : AlignPath G Q (v, i) (G.sink, m)) (bounds : v ≠ G.sink → a ≤ p.graphSteps ∧
      p.graphSteps ≤ b) : gapHeuristic G c v i m a b ≤ p.pathCost c :=
  (mul_le_mul_of_nonneg_right (Nat.mono_cast (minRemainingIndels_le p bounds)) c.gap_nonneg).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) c.mismatch_nonneg))

/-- If each edge of `g` strictly increases a natural rank `r`, a walk of `d` edges from `u`
to `v` satisfies `r u + d ≤ r v`. -/
private theorem rank_bound {g : Digraph V} (r : V → ℕ)
    (inc : ∀ ⦃u v⦄, g.Adj u v → r u < r v) {u v : V} {d : ℕ} (p : RelatesInSteps g.Adj u v d) :
    r u + d ≤ r v := by
  induction p with
  | refl => omega
  | tail _ _ _ _ e ih => have := inc e; omega

/-- For any POA graph and vertex `v`, the set of lengths in edges (including the final sentinel
edge) of walks from `v` to the sink. It is empty if the sink is unreachable. -/
def pathLengths (G : POAGraph V α) (v : V) : Set ℕ := {d | RelatesInSteps G.graph.Adj v G.sink d}

/-- For a POA graph on a finite vertex type, `graph.IsAcyclic` implies that the set of edge
lengths to the sink is finite at every vertex, even when the sink is unreachable. -/
theorem finite_pathLengths [Finite V] (G : POAGraph V α) (v : V) : (pathLengths G v).Finite := by
  let := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := G.acyclic.exists_isTopologicalOrder
  apply (Set.finite_le_nat (σ G.sink).val).subset
  intro d hd
  have key := rank_bound (fun u => (σ u).val) (fun ⦃_ _⦄ e => hσ e) hd
  change d ≤ (σ G.sink).val
  omega

/-- Infimum of the natural edge lengths from `v` to the sink of `G`: the shortest edge length
when the sink is reachable, and zero for the empty length set. -/
noncomputable def dMin (G : POAGraph V α) (v : V) : ℕ := sInf (pathLengths G v)

/-- Supremum of the natural edge lengths from `v` to the sink of `G`: the longest edge length
when the length set is nonempty and bounded, and zero if it is empty or unbounded. -/
noncomputable def dMax (G : POAGraph V α) (v : V) : ℕ := sSup (pathLengths G v)

/-- If `G` is a finite POA DAG and `v` reaches its sink, its set of edge lengths is nonempty
and attains both `dMin` and `dMax`, respectively its least and greatest elements (§2.2). -/
theorem exact_extrema [Finite V] (G : POAGraph V α) {v : V}
    (reach : Relation.ReflTransGen G.graph.Adj v G.sink) :
    IsLeast (pathLengths G v) (dMin G v) ∧ IsGreatest (pathLengths G v) (dMax G v) := by
  have hn : (pathLengths G v).Nonempty := reach.relatesInSteps
  have hb := (finite_pathLengths G v).bddAbove
  exact ⟨⟨Nat.sInf_mem hn, fun _ hd => Nat.sInf_le hd⟩,
    ⟨Nat.sSup_mem hn hb, fun _ hd => le_csSup hb hd⟩⟩

private theorem source_ne_sink {u v : V} (e : G.graph.Adj u v) : u ≠ G.sink :=
  fun h => G.sink_no_out v (h ▸ e)

private theorem projection [DecidableEq V] (p : AlignPath G Q s t) (ht : t.1 = G.sink) :
    RelatesInSteps G.graph.Adj s.1 G.sink (p.graphSteps + if s.1 = G.sink then 0 else 1) := by
  induction p with
  | nil => simp [ht, AlignPath.graphSteps, AlignPath.tally]
  | cons e rest ih =>
    specialize ih ht
    cases e with
    | insertion => simpa [AlignPath.graphSteps, AlignPath.tally] using ih
    | finish e _ =>
      have hs := source_ne_sink (G := G) e
      simp [AlignPath.graphSteps, AlignPath.tally, hs]
      simpa [AlignPath.graphSteps, AlignPath.tally] using RelatesInSteps.head _ _ _ _ e ih
    | matchLetter e hv _ _ | mismatch e hv _ _ | deletion e hv _ =>
      have hs := source_ne_sink (G := G) e
      simp only [hv, ↓reduceIte] at ih
      simpa [AlignPath.graphSteps, AlignPath.tally, hs, Nat.add_comm, Nat.add_assoc,
        Nat.add_left_comm] using RelatesInSteps.head _ _ _ _ e ih

/-- Every completion from a non-sink `v` of a length-`m` query projects to a directed walk to
the sink with exactly `p.graphSteps + 1` edges: the last edge reads no character. -/
theorem AlignPath.relatesInSteps_of_ne_sink {v : V} {i : ℕ} (p : AlignPath G Q (v, i) (G.sink, m))
    (hv : v ≠ G.sink) : RelatesInSteps G.graph.Adj v G.sink (p.graphSteps + 1) := by
  classical
  simpa [hv] using projection p rfl

/-- For any length-`m` query, any completion `p` from `(v,i)`, and any nonnegative linear costs
in an ordered semiring,
suppose that for `v ≠ G.sink` every `d`-edge walk from `v` to the sink satisfies
`a ≤ d - 1 ≤ b`. With decidable vertex equality the resulting heuristic bounds `p.pathCost c`;
no path-length bound or finite vertex type is needed at the sink. -/
theorem gapHeuristic_le_of_edge_bounds [IsOrderedRing K] [DecidableEq V] (c : CostParams K)
    {v : V} {i a b : ℕ}
    (p : AlignPath G Q (v, i) (G.sink, m))
    (bounds : v ≠ G.sink → ∀ d ∈ pathLengths G v, a ≤ d - 1 ∧ d - 1 ≤ b) :
    gapHeuristic G c v i m a b ≤ p.pathCost c := by
  apply gapHeuristic_le_pathCost c p
  intro hv
  simpa using bounds hv _ (p.relatesInSteps_of_ne_sink hv)

/-- In a finite POA DAG, every completion from a non-sink `v` traverses at least `dMin G v - 1`
and at most `dMax G v - 1` graph letters. The completion itself witnesses reachability. -/
theorem AlignPath.exact_bounds [Finite V] {v : V} {i : ℕ} (p : AlignPath G Q (v, i) (G.sink, m))
    (hv : v ≠ G.sink) : dMin G v - 1 ≤ p.graphSteps ∧ p.graphSteps ≤ dMax G v - 1 := by
  have hp := p.relatesInSteps_of_ne_sink hv
  obtain ⟨lo, hi⟩ := exact_extrema G hp.reflTransGen
  have := lo.2 hp
  have := hi.2 hp
  omega

/-- For a finite POA DAG with decidable vertex equality, a length-`m` query, and any nonnegative
mismatch and gap costs in an ordered semiring, subtracting one from the true edge extrema gives a
heuristic bounding the cost of *every* completion from `(v,i)`, including at the sink. -/
theorem gapHeuristic_exact_le [IsOrderedRing K] [Finite V] [DecidableEq V] (c : CostParams K)
    {v : V} {i : ℕ}
    (p : AlignPath G Q (v, i) (G.sink, m)) :
    gapHeuristic G c v i m (dMin G v - 1) (dMax G v - 1) ≤ p.pathCost c :=
  gapHeuristic_le_pathCost c p p.exact_bounds

/-- If positions `pos` increase by exactly one along each edge of `g`, then any `d`-edge walk
from `u` to `v` ends at position `pos u + d`. No finiteness hypothesis is needed. -/
private theorem position_eq {g : Digraph V} (pos : V → ℕ)
    (step : ∀ ⦃u v⦄, g.Adj u v → pos v = pos u + 1) {u v : V} {d : ℕ}
    (p : RelatesInSteps g.Adj u v d) : pos v = pos u + d :=
  (p.apply_le_apply_add pos fun _ _ e => (step e).le).antisymm
    (rank_bound pos (fun _ _ e => (step e).ge) p)

/-- Suppose positions biject the vertices of a POA DAG with `0,…,n+1`, the sink is last, and
edges are exactly the increments by one. At any `v`, both exact edge extrema minus one equal
`n - pos(v)` (zero at the sink by natural subtraction). Thus this chain has one remaining
reference length, regardless of its labels. -/
theorem chain_extrema {n : ℕ} (pos : V ≃ Fin (n + 2)) (last : (pos G.sink).val = n + 1)
    (edges : ∀ u v, G.graph.Adj u v ↔ (pos v).val = (pos u).val + 1) (v : V) :
    dMin G v - 1 = n - (pos v).val ∧ dMax G v - 1 = n - (pos v).val := by
  let := Fintype.ofEquiv _ pos.symm
  have existsPath (d : ℕ) (u : V) (hd : (pos u).val + d = n + 1) :
      RelatesInSteps G.graph.Adj u G.sink d := by
    induction d generalizing u with
    | zero =>
      have hu : u = G.sink := pos.injective (Fin.ext (by omega))
      subst u
      exact .refl _
    | succ d ih =>
      let w := pos.symm ⟨(pos u).val + 1, by omega⟩
      have hw : (pos w).val = (pos u).val + 1 := by simp [w]
      exact .head _ _ _ _ ((edges u w).mpr hw) (ih w (by omega))
  have hv := (pos v).isLt
  have hp := existsPath (n + 1 - (pos v).val) v (by omega)
  obtain ⟨lo, hi⟩ := exact_extrema G hp.reflTransGen
  have fixed {d} (p : RelatesInSteps G.graph.Adj v G.sink d) :=
    position_eq (fun u => (pos u).val) (fun ⦃u w⦄ => (edges u w).mp) p
  have := fixed lo.1
  have := fixed hi.1
  omega

/-- For decidable vertex equality, a chain numbered bijectively from `0` to `n+1` with the sink
last and exactly the consecutive edges, the exact-extrema indel estimate at `(v,i)` equals the
pairwise diagonal distance `Nat.dist (m - i) (n - pos(v))`. Both remainders use natural
subtraction: at the sink `n - (n + 1) = 0`, so the distance is `m - i`, hence zero at `i = m`. -/
theorem chain_minRemainingIndels [DecidableEq V] {n : ℕ} (pos : V ≃ Fin (n + 2))
    (last : (pos G.sink).val = n + 1)
    (edges : ∀ u v, G.graph.Adj u v ↔ (pos v).val = (pos u).val + 1) (v : V) (i m : ℕ) :
    minRemainingIndels G v i m (dMin G v - 1) (dMax G v - 1) =
      Nat.dist (m - i) (n - (pos v).val) := by
  obtain ⟨lo, hi⟩ := chain_extrema pos last edges v
  rw [lo, hi]
  by_cases hv : v = G.sink
  · subst v
    simp [minRemainingIndels, Nat.dist, last]
  · simp only [minRemainingIndels, ite_eq_right hv, Nat.dist]
    split <;> (try split) <;> omega

namespace GreedyExample

-- The test module uses `graph`, `query`, `costs`, and `deleteC` to check the witness's edit
-- counts and compare its cost with that of arbitrary completions.

/-- The two-branch alphabet graph on `Fin 10`: positions `1,…,5` spell `AXXXX`, positions
`6,…,8` spell `CAB`, `0` is the start and `9` is the shared character-free sink. -/
def graph : POAGraph (Fin 10) Char where
  graph := ⟨fun u v => if u = 0 then v = 1 ∨ v = 6 else if u = 5 then v = 9 else
    v.val = u.val + 1⟩
  acyclic := by
    apply Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 10).symm)
    unfold Digraph.IsTopologicalOrder
    decide
  start := 0
  sink := 9
  start_ne_sink := by decide
  start_no_in := by decide
  sink_no_out := by decide
  label := fun u => if u = 1 ∨ u = 7 then 'A' else if u = 6 then 'C' else if u = 8 then 'B'
    else 'X'

private instance (u v : Fin 10) : Decidable (graph.graph.Adj u v) := by
  unfold graph
  dsimp only
  infer_instance

/-- The two-letter query `AB`, with indices `0` and `1`. -/
def query (i : Fin 2) : Char := if i = 0 then 'A' else 'B'

/-- Unit cost per gap and cost three per mismatch; matches and the sentinel edge cost zero. -/
def costs : CostParams ℕ := ⟨3, 1, by decide, by decide⟩

/-- A completion for `AB` in the two-branch graph: delete `C` at position `6`, match `A` at `7`
and `B` at `8`, then enter the sink without consuming a letter. -/
def deleteC : AlignPath graph query (graph.start, 0) (graph.sink, 2) :=
  .cons (.deletion (v := 6) (by decide) (by decide) (by decide)) <|
  .cons (.matchLetter (v := 7) (by decide) (by decide) (by decide) (by decide)) <|
  .cons (.matchLetter (v := 8) (by decide) (by decide) (by decide) (by decide)) <|
  .cons (.finish (by decide) (by decide)) (.nil (by decide))

/-- In the `AB` example the other branch has a free first match: the edge from the start to
vertex `1` consumes the first query letter `A`. -/
theorem first_match : AlignStep graph query .matchLetter (graph.start, 0) (1, 1) :=
  .matchLetter (by decide) (by decide) (by decide) (by decide)

private def remainingEdges (u : Fin 10) : ℕ :=
  if u = 9 then 0 else if u = 0 then 4 else if u.val ≤ 5 then 6 - u.val else 9 - u.val

private theorem remaining_bound {u v : Fin 10} {d : ℕ} (q : RelatesInSteps graph.graph.Adj u v d) :
    remainingEdges u ≤ remainingEdges v + d := by
  have edge : ∀ u v, graph.graph.Adj u v → remainingEdges u ≤ remainingEdges v + 1 := by decide
  induction q with
  | refl => omega
  | tail _ _ _ _ e ih => have := edge _ _ e; omega

private theorem lower_cost (p : AlignPath graph query (graph.start, 0) (graph.sink, 2)) :
    1 ≤ p.pathCost costs := by
  have h := remaining_bound (p.relatesInSteps_of_ne_sink (by decide))
  change 4 ≤ 0 + (p.graphSteps + 1) at h
  have hd := p.dist_le_indelCount
  simp only [Nat.dist] at hd
  simp [AlignPath.pathCost, costs]
  omega

/-- For `AB` and the two branches `AXXXX` and `CAB`, with unit gaps and mismatch cost three,
the explicit path deleting `C` has cost one, all completions cost at least one, and any
completion after taking the available first match on `AXXXX` costs strictly more than one.
Thus a match on one branch does not justify suppressing gaps on its sibling (§2.3). -/
theorem counterexample : deleteC.pathCost costs = 1 ∧
    (∀ p : AlignPath graph query (graph.start, 0) (graph.sink, 2), 1 ≤ p.pathCost costs) ∧
    ∀ p : AlignPath graph query (1, 1) (graph.sink, 2),
      1 < (AlignPath.cons first_match p).pathCost costs := by
  refine ⟨rfl, lower_cost, fun p => ?_⟩
  have hl := remaining_bound (p.relatesInSteps_of_ne_sink (by decide))
  change 5 ≤ 0 + (p.graphSteps + 1) at hl
  have hd := p.dist_le_indelCount
  unfold Nat.dist at hd
  have free : (AlignPath.cons first_match p).pathCost costs = p.pathCost costs := by
    simp [AlignPath.pathCost, AlignPath.mismatchCount, AlignPath.indelCount, AlignPath.insertions,
      AlignPath.deletions, AlignPath.tally]
  rw [free]
  simp [AlignPath.pathCost, costs]
  omega

/-- In the `AB` graph with mismatch cost three and unit gaps, every complete alignment whose
first step is a match *or a mismatch* costs strictly more than one. Thus retaining mismatches
while suppressing both kinds of initial gap still discards every optimal alignment. -/
theorem no_optimum_without_initial_gap {op : Edit} {t : Fin 10 × ℕ}
    (e : AlignStep graph query op (graph.start, 0) t) (p : AlignPath graph query t (graph.sink, 2))
    (nongap : op = .matchLetter ∨ op = .mismatch) : 1 < (AlignPath.cons e p).pathCost costs := by
  cases e with
  | @matchLetter _ v _ h _ _ same =>
    have onlyA : ∀ w, graph.graph.Adj graph.start w → graph.label w = 'A' → w = 1 := by decide
    have hv := onlyA v h same
    subst v
    exact counterexample.2.2 p
  | mismatch =>
    simp [AlignPath.pathCost, AlignPath.mismatchCount, AlignPath.tally, costs]
    omega
  | _ => simp at nongap

end GreedyExample

end Cslib.Bioinformatics.Alignment.POAGapHeuristic
