/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.POAGapHeuristic
public import CSLibExt.Algorithms.Lean.AStar.Consistent
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# The remaining-gap heuristic along partial order alignments

In a finite POA DAG, each vertex that reaches the sink has paths attaining both `dMin` and
`dMax`, the shortest and longest lengths in edges. The definitions also accept infinite DAGs:
if the lengths to the sink are unbounded, `dMax` is zero, not an attained maximum.

With decidable vertex equality, every completion in a finite POA DAG has at least
`remainingIndels` indels. This bound need not be attained: not every length between the shortest
and longest paths need occur. With zero match cost and nonnegative mismatch and linear gap
penalties in an ordered semiring, `remainingGapCost` bounds the cost of every such completion.

Source: L. R. van Dijk, A. L. Manson, A. M. Earl, K. V. Garimella and T. Abeel,
“Fast and exact gap-affine partial order alignment with POASTA”, *Bioinformatics* (2024),
btae757, §§2.1–2.4, Definitions 1–2 and Lemma 1. The heuristic here uses the linear cost model;
the edge inequalities below do not assume an affine gap-opening penalty.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.POAGapHeuristic

open Cslib.Bioinformatics.Alignment.POAGapHeuristic Relation

variable {V α K : Type*} {m : ℕ} {G : POAGraph V α} {Q : Fin m → α}
variable {s t z : V × ℕ} {op : Edit}

/-- For a POA DAG with decidable vertex equality, query length `m` and state `(v,i)`, use
`dMin G v - 1` and `dMax G v - 1` in Definition 1 when `v` is not the sink; at the sink return
`m - i`. Subtraction is truncated at zero. In a finite DAG, if `v` reaches the sink, the two
edge lengths are attained. At a non-sink `v`, subtracting one then omits the final sentinel edge.
The resulting estimate bounds the indel count of every completion in a finite POA DAG. -/
noncomputable def remainingIndels [DecidableEq V] (G : POAGraph V α) (m : ℕ) (s : V × ℕ) : ℕ :=
  minRemainingIndels G s.1 s.2 m (dMin G s.1 - 1) (dMax G s.1 - 1)

variable [Semiring K] [PartialOrder K]

/-- For a POA DAG with decidable vertex equality, query length `m`, state `s` and nonnegative
mismatch and linear gap penalties in a partially ordered semiring, multiply `remainingIndels`
by the gap penalty (Definition 2). If the DAG is finite and the semiring is ordered, this product
is a lower bound on the cost of every completion from `s`, with zero cost per match. -/
noncomputable def remainingGapCost [DecidableEq V] (G : POAGraph V α) (m : ℕ) (c : CostParams K)
    (s : V × ℕ) : K := remainingIndels G m s * c.gapCost

/-- For linear penalties in a partially ordered semiring, a mismatch costs the mismatch penalty,
an insertion or deletion costs one gap penalty, and a match or sentinel step costs zero. -/
def editCost (c : CostParams K) : Edit → K
  | .mismatch => c.mismatchCost
  | .insertion | .deletion => c.gapCost
  | .matchLetter | .finish => 0

/-- For any legal step followed by any legal path and nonnegative linear penalties in a partially
ordered semiring, prepending the step adds exactly its edit cost to the path cost. -/
theorem pathCost_cons (c : CostParams K) (e : AlignStep G Q op s t) (p : AlignPath G Q t z) :
    (AlignPath.cons e p).pathCost c = editCost c op + p.pathCost c := by
  cases op <;> simp [editCost, AlignPath.pathCost, AlignPath.indelCount, AlignPath.mismatchCount,
    AlignPath.insertions, AlignPath.deletions, AlignPath.tally, add_mul, add_comm, add_left_comm,
    add_assoc]

/-- For any legal alignment path, the match count is the number of steps pairing equal letters. -/
def matchCount (p : AlignPath G Q s t) : ℕ := p.tally fun op => if op = .matchLetter then 1 else 0

/-- For any legal alignment path from `s` to `t` and nonnegative linear penalties in a partially
ordered semiring, matches, mismatches and insertions advance the query cursor; the cost is the
match count times zero plus the mismatch and indel counts times their respective penalties. -/
theorem linear_accounting (p : AlignPath G Q s t) (c : CostParams K) :
    s.2 + matchCount p + p.mismatchCount + p.insertions = t.2 ∧
    p.pathCost c = matchCount p * (0 : K) + p.mismatchCount * c.mismatchCost +
      p.indelCount * c.gapCost := by
  refine ⟨?_, by simp [AlignPath.pathCost]⟩
  induction p with
  | nil => simp [matchCount, AlignPath.tally, AlignPath.mismatchCount, AlignPath.insertions]
  | cons e _ ih =>
    cases e <;> simp_all [matchCount, AlignPath.tally, AlignPath.mismatchCount,
      AlignPath.insertions] <;> omega

/-- With decidable vertex equality, the estimate at the sink is the remaining query length for
all natural cursors and query lengths, using truncated subtraction. -/
@[simp] theorem remainingIndels_sink [DecidableEq V] (G : POAGraph V α) (m i : ℕ) :
    remainingIndels G m (G.sink, i) = m - i := by simp [remainingIndels, minRemainingIndels]

/-- With decidable vertex equality and nonnegative linear penalties in a partially ordered
semiring, the estimate at the sink with cursor equal to the query length is zero. -/
@[simp] theorem remainingGapCost_goal [DecidableEq V] (G : POAGraph V α) (m : ℕ)
    (c : CostParams K) : remainingGapCost G m c (G.sink, m) = 0 := by simp [remainingGapCost]

/-- In a finite POA DAG, every completion from a non-sink `v` at query cursor `i` forces at least
`(m-i) - (dMax G v - 1)` insertions and at least `(dMin G v - 1) - (m-i)` deletions. Both
bounds are truncated at zero and refer to the two counts separately (Lemma 1). -/
theorem forced_insertions_deletions [Finite V] {v : V} {i : ℕ} (hv : v ≠ G.sink)
    (p : AlignPath G Q (v, i) (G.sink, m)) :
    (m - i) - (dMax G v - 1) ≤ p.insertions ∧ (dMin G v - 1) - (m - i) ≤ p.deletions := by
  obtain ⟨hlo, hhi⟩ := p.exact_bounds hv
  have balance := p.conservation
  omega

/-- For a finite POA DAG with decidable vertex equality, a length-`m` query, nonnegative linear
penalties in an ordered semiring and any completion from `(v,i)` to `(sink,m)`, the exact-extrema
estimate bounds both the path's indel count and, after scaling by the gap penalty, its cost.
This includes the sink; no separate reachability hypothesis is required (Lemma 1). -/
theorem admissible [Finite V] [DecidableEq V] [IsOrderedRing K] (c : CostParams K) {v : V} {i : ℕ}
    (p : AlignPath G Q (v, i) (G.sink, m)) :
    remainingIndels G m (v, i) ≤ p.indelCount ∧ remainingGapCost G m c (v, i) ≤ p.pathCost c :=
  ⟨minRemainingIndels_le p p.exact_bounds, gapHeuristic_exact_le c p⟩

private theorem extrema_step [Finite V] {u v : V} (e : G.graph.Adj u v) (hv : v ≠ G.sink)
    (reach : ReflTransGen G.graph.Adj v G.sink) :
    0 < dMin G v ∧ dMin G v ≤ dMax G v ∧ dMin G u ≤ dMin G v + 1 ∧ dMax G v + 1 ≤ dMax G u := by
  obtain ⟨vlo, vhi⟩ := exact_extrema G reach
  obtain ⟨ulo, uhi⟩ := exact_extrema G (.head e reach)
  have pos : dMin G v ≠ 0 := by
    intro hz
    have h : RelatesInSteps G.graph.Adj v G.sink (dMin G v) := vlo.1
    rw [hz] at h
    exact hv (RelatesInSteps.zero_iff.mp h)
  exact ⟨Nat.pos_of_ne_zero pos, vlo.2 vhi.1, ulo.2 (.head _ _ _ _ e vlo.1),
    uhi.2 (.head _ _ _ _ e vhi.1)⟩

private theorem estimate_at_char [Finite V] [DecidableEq V] {u v : V} (e : G.graph.Adj u v)
    (hv : v ≠ G.sink) (reach : ReflTransGen G.graph.Adj v G.sink) {i j : ℕ} (hij : i ≤ j)
    (hji : j ≤ i + 1) (hm : j ≤ m) :
    remainingIndels G m (u, i) ≤ (i + 1 - j) + remainingIndels G m (v, j) := by
  have hu : u ≠ G.sink := fun h => G.sink_no_out v (h ▸ e)
  obtain ⟨hpos, hord, hlo, hhi⟩ := extrema_step e hv reach
  simp only [remainingIndels, minRemainingIndels, hu, hv, ↓reduceIte]
  split_ifs <;> omega

private theorem estimate_insert [Finite V] [DecidableEq V] {u : V} {i : ℕ}
    (reach : ReflTransGen G.graph.Adj u G.sink) :
    remainingIndels G m (u, i) ≤ 1 + remainingIndels G m (u, i + 1) := by
  obtain ⟨lo, hi⟩ := exact_extrema G reach
  have hord := lo.2 hi.1
  simp only [remainingIndels, minRemainingIndels]
  split_ifs <;> omega

private theorem estimate_finish [Finite V] [DecidableEq V] {u : V} (e : G.graph.Adj u G.sink)
    (i : ℕ) : remainingIndels G m (u, i) ≤ remainingIndels G m (G.sink, i) := by
  have lo := (exact_extrema G (ReflTransGen.single e)).1
  have h : dMin G u ≤ 1 := lo.2 (RelatesInSteps.single e)
  have hu : u ≠ G.sink := fun hu => G.sink_no_out _ (hu ▸ e)
  rw [remainingIndels_sink]
  simp only [remainingIndels, minRemainingIndels, hu, ↓reduceIte]
  split_ifs <;> omega

/-- In a finite POA DAG with decidable vertex equality, for a length-`m` query and nonnegative
linear penalties in an ordered semiring, each legal alignment edge whose target vertex reaches
the sink satisfies `h(source) ≤ cost(edge) + h(target)`, including uncharged sentinel edges. -/
theorem consistent [Finite V] [DecidableEq V] [IsOrderedRing K] (c : CostParams K)
    (e : AlignStep G Q op s t) (reach : ReflTransGen G.graph.Adj t.1 G.sink) :
    remainingGapCost G m c s ≤ editCost c op + remainingGapCost G m c t := by
  have scale {a b : ℕ} (h : a ≤ b) : (a : K) * c.gapCost ≤ (b : K) * c.gapCost :=
    mul_le_mul_of_nonneg_right (Nat.mono_cast h) c.gap_nonneg
  cases e with
  | matchLetter e hv h _ | mismatch e hv h _ =>
    have hb := estimate_at_char e hv reach (Nat.le_succ _) (le_refl _) h
    simp only [Nat.sub_self, zero_add] at hb
    exact (scale hb).trans (le_add_of_nonneg_left (by
      first | exact c.mismatch_nonneg | exact le_rfl))
  | @insertion u i hi =>
    simpa [remainingGapCost, editCost, add_mul] using
      scale (estimate_insert (i := i) (m := m) reach)
  | @deletion u v i e hv hi =>
    have hb := estimate_at_char e hv reach (le_refl i) (Nat.le_succ _) hi
    simpa [remainingGapCost, editCost, add_mul] using scale hb
  | finish e _ => simpa [remainingGapCost, editCost] using scale (estimate_finish (m := m) e _)

private def join {x y z : V × ℕ} (p : AlignPath G Q x y) (q : AlignPath G Q y z) :
    AlignPath G Q x z := match p with
  | .nil _ => q
  | .cons e rest => .cons e (join rest q)

private theorem join_cost (c : CostParams K) (p : AlignPath G Q s t) (q : AlignPath G Q t z) :
    (join p q).pathCost c = p.pathCost c + q.pathCost c := by
  induction p with
  | nil => simp [join, AlignPath.pathCost, AlignPath.indelCount, AlignPath.mismatchCount,
      AlignPath.insertions, AlignPath.deletions, AlignPath.tally]
  | cons e rest ih => simp only [join, pathCost_cons, ih, add_assoc]

private theorem uniform_cost (c : CostParams K) {k : ℕ}
    (w : RelatesInSteps (AlignStep G Q op) s t k) (hs : s.2 ≤ m) :
    ∃ p : AlignPath G Q s t, p.pathCost c = k * editCost c op := by
  induction w using RelatesInSteps.head_induction_on with
  | hrefl =>
    exact ⟨.nil hs, by simp [AlignPath.pathCost, AlignPath.indelCount, AlignPath.mismatchCount,
      AlignPath.insertions, AlignPath.deletions, AlignPath.tally]⟩
  | hhead e _ ih =>
    obtain ⟨p, hp⟩ := ih (by cases e <;> simp <;> omega)
    exact ⟨.cons e p, by rw [pathCost_cons, hp]; simp [add_mul, add_comm]⟩

/-- For a POA graph, a length-`m` query, a source state and an exit vertex, the best-case
exit cursors of §2.4 are those reachable using only legal matches. The empty run is included
only at a valid source cursor. -/
def bestCaseExits (G : POAGraph V α) (Q : Fin m → α) (s : V × ℕ) (exit : V) : Set ℕ :=
  {j | s.2 ≤ m ∧ ∃ k, RelatesInSteps (AlignStep G Q .matchLetter) s (exit, j) k}

private theorem match_positions {k : ℕ} (w : RelatesInSteps (AlignStep G Q .matchLetter) s t k) :
    RelatesInSteps G.graph.Adj s.1 t.1 k ∧ t.2 = s.2 + k := by
  induction w with
  | refl => exact ⟨.refl _, rfl⟩
  | tail _ _ _ _ e ih =>
    cases e with
    | matchLetter edge _ _ _ => exact ⟨.tail _ _ _ _ ih.1 edge, by dsimp at *; omega⟩

private theorem bounded_lengths [Finite V] (G : POAGraph V α) (u v : V) :
    BddAbove {d | RelatesInSteps G.graph.Adj u v d} := by
  let := Fintype.ofFinite V
  obtain ⟨rank, inc⟩ := G.acyclic.exists_isTopologicalOrder
  have bound {a b : V} {k : ℕ} (p : RelatesInSteps G.graph.Adj a b k) :
      (rank a).val + k ≤ (rank b).val := by
    induction p with
    | refl => omega
    | tail _ _ _ _ e ih => have h := (inc e : _ < _); change _ < (rank _).val at h; omega
  exact ⟨(rank v).val, fun _ h => (Nat.le_add_left _ _).trans (bound h)⟩

/-- In a finite POA DAG, for a length-`m` query, any source `(v,i)`, exit `t`, and nonnegative
linear costs in a partially ordered semiring, a best-case exit cursor `j` lies between `i` plus
the shortest and longest `v`–`t` edge lengths and has a zero-cost alignment from `(v,i)`.
No converse or bound on exits reached using gaps is asserted (§2.4). -/
theorem bestCaseExit_bounds [Finite V] (c : CostParams K) {v t : V} {i j : ℕ}
    (exit : j ∈ bestCaseExits G Q (v, i) t) :
    let lengths := {d | RelatesInSteps G.graph.Adj v t d}
    i + sInf lengths ≤ j ∧ j ≤ i + sSup lengths ∧
      ∃ p : AlignPath G Q (v, i) (t, j), p.pathCost c = 0 := by
  obtain ⟨hi, k, run⟩ := exit
  obtain ⟨walk, hj⟩ := match_positions run
  have hmem : k ∈ {d | RelatesInSteps G.graph.Adj v t d} := walk
  obtain ⟨p, hp⟩ := uniform_cost c run hi
  dsimp only at hj ⊢
  exact ⟨hj ▸ Nat.add_le_add_left (Nat.sInf_le hmem) i,
    hj ▸ Nat.add_le_add_left (le_csSup (bounded_lengths G v t) hmem) i,
    p, by simpa [editCost] using hp⟩

/-- For any alignment prefix ending at `(t,j)` of a length-`m` query, if `j+k ≤ m`, there is
an alignment to `(t,j+k)` costing exactly the prefix cost plus `k` times the gap cost, for
nonnegative linear penalties in a partially ordered semiring (§2.4, implicit insertions). -/
theorem extend_insertions (c : CostParams K) {t : V} {j k : ℕ} (p : AlignPath G Q s (t, j))
    (valid : j + k ≤ m) : ∃ q : AlignPath G Q s (t, j + k),
      q.pathCost c = p.pathCost c + k * c.gapCost := by
  have run : RelatesInSteps (AlignStep G Q .insertion) (t, j) (t, j + k) k := by
    induction k with
    | zero => exact .refl _
    | succ k ih => exact .tail _ _ _ _ (ih (by omega)) (.insertion (by omega))
  obtain ⟨q, hq⟩ := uniform_cost c run (by dsimp; omega)
  exact ⟨join p q, by rw [join_cost, hq]; rfl⟩

/-- For any alignment prefix ending at `(t,j)` of a length-`m` query, a valid cursor `j ≤ m`,
and any `k`-edge walk from `t` to a non-sink `v`, there is an alignment to `(v,j)` costing the
prefix cost plus `k` times the gap cost, for nonnegative linear penalties in a partially ordered
semiring (§2.4, implicit deletions). -/
theorem extend_deletions (c : CostParams K) {t v : V} {j k : ℕ} (p : AlignPath G Q s (t, j))
    (valid : j ≤ m) (walk : RelatesInSteps G.graph.Adj t v k) (hv : v ≠ G.sink) :
    ∃ q : AlignPath G Q s (v, j), q.pathCost c = p.pathCost c + k * c.gapCost := by
  have lift {a b : V} {d : ℕ} (w : RelatesInSteps G.graph.Adj a b d) (hb : b ≠ G.sink) :
      RelatesInSteps (AlignStep G Q .deletion) (a, j) (b, j) d := by
    induction w with
    | refl => exact .refl _
    | tail _ _ _ _ e ih =>
      exact .tail _ _ _ _ (ih fun heq => G.sink_no_out _ (heq ▸ e)) (.deletion e hb valid)
  obtain ⟨q, hq⟩ := uniform_cost c (lift walk hv) valid
  exact ⟨join p q, by rw [join_cost, hq]; rfl⟩

section Search

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.DirectedAdjacency Cslib.Algorithms.Lean.AStar

variable {n : ℕ} (σ : Fin n ≃ V × Fin (m + 1))

namespace SearchGraph

/-- For a numbering of all vertices and valid cursors of a length-`m` query, decode a search
vertex as a graph vertex and its natural query cursor. -/
def state (u : Fin n) : V × ℕ := ((σ u).1, (σ u).2.val)

/-- For a numbering of the vertex–cursor pairs of a length-`m` query, encode a state whose
cursor is at most `m`. -/
def number (s : V × ℕ) (hs : s.2 ≤ m) : Fin n :=
  σ.symm (s.1, ⟨s.2, Nat.lt_succ_of_le hs⟩)

@[simp] private theorem state_number (s : V × ℕ) (hs : s.2 ≤ m) :
    state σ (number σ s hs) = s := by simp [state, number]

/-- Given a POA DAG, a length-`m` query and a numbering of its vertex–cursor pairs, enumerate
all legal alignment edges whose target graph vertex can still reach the sink. -/
noncomputable def graphOf (G : POAGraph V α) (Q : Fin m → α) : DirectedAdjacency (Fin n) := by
  classical
  exact { vertices := List.finRange n, vertices_nodup := List.nodup_finRange n,
          vertices_complete := fun _ => List.mem_finRange _,
          adjacency := fun u => (List.finRange n).filter fun v => decide
            (ReflTransGen G.graph.Adj (state σ v).1 G.sink ∧
              ∃ op, AlignStep G Q op (state σ u) (state σ v)) }

private theorem edge_iff {u v : Fin n} : (graphOf σ G Q).Edge u v ↔
    ReflTransGen G.graph.Adj (state σ v).1 G.sink ∧
      ∃ op, AlignStep G Q op (state σ u) (state σ v) := by
  classical
  simp [graphOf, DirectedAdjacency.Edge]

/-- Endpoint weight for a POA DAG, length-`m` query and natural linear penalties. Equal vertices
are charged a gap; otherwise entry to the sink is free, a fixed cursor costs a gap, and a change
of cursor with source cursor below `m` costs the mismatch penalty exactly on unequal letters.
The residual case costs zero; only values on legal edges are used by search. -/
noncomputable def weight (G : POAGraph V α) (Q : Fin m → α) (c : CostParams ℕ)
    (s t : V × ℕ) : ℕ := by
  classical
  exact if s.1 = t.1 then c.gapCost else if t.1 = G.sink then 0 else if s.2 = t.2 then c.gapCost
    else if hi : s.2 < m then if G.label t.1 = Q ⟨s.2, hi⟩ then 0 else c.mismatchCost else 0

private theorem weight_step (c : CostParams ℕ) (e : AlignStep G Q op s t) :
    weight G Q c s t = editCost c op := by
  have ne {u v : V} (edge : G.graph.Adj u v) : u ≠ v := fun eq => G.acyclic.irrefl v (eq ▸ edge)
  cases e with
  | matchLetter e hv hi same | mismatch e hv hi same => simp [weight, editCost, ne e, hv, hi, same]
  | deletion e hv _ => simp [weight, editCost, ne e, hv]
  | finish e _ => simp [weight, editCost, ne e]
  | insertion => simp [weight, editCost]

private theorem path_reach (p : AlignPath G Q s t) : ReflTransGen G.graph.Adj s.1 t.1 := by
  induction p with
  | nil => exact .refl
  | cons e _ ih => cases e <;> first | exact ih | exact .head (by assumption) ih

private theorem listWeight_cons {A : Type*} (w : A → A → ℕ) (x : A) {xs : List A} (h : xs ≠ []) :
    pathWeight w (x :: xs) = w x (xs.head h) + pathWeight w xs := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons y ys => rfl

private noncomputable abbrev wgt (G : POAGraph V α) (Q : Fin m → α) (c : CostParams ℕ)
    (a b : Fin n) : ℕ :=
  weight G Q c (state σ a) (state σ b)

private theorem of_search_path (c : CostParams ℕ) {a b : Fin n} {d : ℕ}
    (p : HasPathWeight (graphOf σ G Q) (wgt σ G Q c) a b d) :
    ∃ q : AlignPath G Q (state σ a) (state σ b), q.pathCost c = d := by
  obtain ⟨l, hl, rfl⟩ := p
  induction hl using List.IsChainFromTo.head_induction_on with
  | h_refl =>
    refine ⟨.nil (Nat.le_of_lt_succ (σ _).2.isLt), ?_⟩
    simp [AlignPath.pathCost, AlignPath.mismatchCount, AlignPath.indelCount, AlignPath.insertions,
      AlignPath.deletions, AlignPath.tally, pathWeight]
  | @h_head u v _ tail edge path ih =>
    obtain ⟨op, e⟩ := ((edge_iff σ).mp edge).2
    obtain ⟨q, hq⟩ := ih
    refine ⟨.cons e q, ?_⟩
    rw [pathCost_cons, hq, listWeight_cons _ _ path.ne_nil, path.head_eq, wgt, weight_step c e]

private theorem to_search_path (c : CostParams ℕ) (p : AlignPath G Q s t)
    (live : ReflTransGen G.graph.Adj t.1 G.sink) (a b : Fin n)
    (ha : state σ a = s) (hb : state σ b = t) :
    HasPathWeight (graphOf σ G Q) (wgt σ G Q c) a b (p.pathCost c) := by
  induction p generalizing a b with
  | nil =>
    have h := ha.trans hb.symm
    have h₁ := congrArg (Prod.fst : V × ℕ → V) h
    have h₂ := congrArg (Prod.snd : V × ℕ → ℕ) h
    have hab : a = b := σ.injective (Prod.ext h₁ (Fin.ext h₂))
    subst b
    refine ⟨[a], List.isChainFromTo_singleton, ?_⟩
    simp [AlignPath.pathCost, AlignPath.mismatchCount, AlignPath.indelCount, AlignPath.insertions,
      AlignPath.deletions, AlignPath.tally, pathWeight]
  | @cons s t z op e rest ih =>
    have valid : t.2 ≤ m := by cases e <;> simp <;> omega
    let v := number σ t valid
    have hv : state σ v = t := state_number σ t valid
    obtain ⟨l, path, hw⟩ := ih live v b hv hb
    have edge : (graphOf σ G Q).Edge a v := by
      apply (edge_iff σ).mpr
      rw [ha, hv]
      exact ⟨(path_reach rest).trans live, op, e⟩
    refine ⟨a :: l, path.cons edge, ?_⟩
    rw [listWeight_cons _ _ path.ne_nil, path.head_eq, hw, pathCost_cons, wgt, ha, hv,
      weight_step c e]

end SearchGraph

open SearchGraph

/-- Given a numbering of all vertices and valid query cursors, decidable vertex equality and
nonnegative natural linear penalties, return the dense A* cost from `(start,0)` to `(sink,m)`.
Edges into graph vertices unable to reach the sink are omitted. -/
noncomputable def alignmentAStar [DecidableEq V] (G : POAGraph V α) (Q : Fin m → α)
    (c : CostParams ℕ) : Option ℕ :=
  ((aStar (graphOf σ G Q) (fun a b => weight G Q c (state σ a) (state σ b))
    (remainingGapCost G m c ∘ state σ) (number σ (G.start, 0) (Nat.zero_le m))).ret.g).get
    (number σ (G.sink, m) (le_refl m))

/-- Given a finite POA DAG with decidable vertex equality, a length-`m` query, any numbering of
its vertices paired with all valid cursors, natural linear penalties, and at least one complete
alignment, A* returns a finite cost attained by an alignment and minimal among all alignments. -/
theorem alignmentAStar_optimal [Finite V] [DecidableEq V] (c : CostParams ℕ)
    (p : AlignPath G Q (G.start, 0) (G.sink, m)) :
    ∃ d, alignmentAStar σ G Q c = some d ∧
      IsLeast {k | ∃ q : AlignPath G Q (G.start, 0) (G.sink, m), q.pathCost c = k} d := by
  let a := number σ (G.start, 0) (Nat.zero_le m)
  let b := number σ (G.sink, m) (le_refl m)
  have ha : state σ a = (G.start, 0) := state_number ..
  have hb : state σ b = (G.sink, m) := state_number ..
  have hc : Consistent (graphOf σ G Q) (wgt σ G Q c) (remainingGapCost G m c ∘ state σ) := by
    intro u v edge
    obtain ⟨live, op, e⟩ := (edge_iff σ).mp edge
    simpa only [Function.comp_apply, wgt, weight_step c e] using consistent c e live
  let hfun := remainingGapCost G m c ∘ state σ
  change ∃ d, (aStar (graphOf σ G Q) (wgt σ G Q c) hfun a).ret.g.get b = some d ∧ _
  cases h : (aStar (graphOf σ G Q) (wgt σ G Q c) hfun a).ret.g.get b with
  | none =>
    have noPath := (aStar_distance_eq_none_iff (graph := graphOf σ G Q) (weight := wgt σ G Q c)
      (h := hfun) a b).mp h
    exact (noPath ((reachable_iff_exists_hasPathWeight _ (wgt σ G Q c) _ _).mpr
      ⟨_, to_search_path σ c p .refl a b ha hb⟩)).elim
  | some d =>
    refine ⟨d, rfl, ?_, ?_⟩
    · change ∃ q : AlignPath G Q (G.start, 0) (G.sink, m), q.pathCost c = d
      have attained : ∃ q : AlignPath G Q (state σ a) (state σ b), q.pathCost c = d :=
        of_search_path σ c (aStar_distance_realized a hc h)
      rw [ha, hb] at attained
      exact attained
    · rintro k ⟨q, rfl⟩
      exact aStar_distance_minimal a hc h (to_search_path σ c q .refl a b ha hb)

end Search

end Domains.Biology.Bioinformatics.POAGapHeuristic
