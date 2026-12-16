/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Periodic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Eulerian circuits with turning costs

Following Ellis-Monaghan, McDowell, Moffatt and Pangborn, an edge-indexed multigraph (no loops,
parallel edges allowed) carries turning costs: a non-negative rational number `w v {e, f}` for
each vertex `v` and each unordered pair of edges. The turns of a closed indexed walk are its
consecutive pairs of edges, read cyclically, each with the vertex where they meet; its turn pairs
at `v` are the unordered pairs of the turns at `v`, and its turning cost is the sum of
`w v {e, f}` over its turns. For an Eulerian circuit, the turn pairs at each vertex `v` form a
transition system at `v`: every edge incident with `v` lies in exactly one of them.

Main definitions:

* `EdgeIndexedMultigraph.IsPairing`, `EdgeIndexedMultigraph.IsTransitionSystem`: pairings and
  transition systems at a vertex;
* `EdgeIndexedMultigraph.IndexedWalk.turns`, `IndexedWalk.transitionSystem`,
  `IndexedWalk.turningCost`: the turns of a walk, its turn pairs at a vertex and its turning
  cost;
* `EdgeIndexedMultigraph.IsOptimalEulerianCircuit`: an Eulerian circuit of minimum turning cost;
* `EdgeIndexedMultigraph.subdivideTwice`, `EdgeIndexedMultigraph.lineWeight`,
  `EdgeIndexedMultigraph.tourWeight`: the multigraph obtained by subdividing every edge twice, the
  turning-cost weights on the line graph of that multigraph, and the weight of a walk there.

Main results, for an edge-indexed multigraph `M` with turning costs `w`:

* `isTransitionSystem_transitionSystem`: for an Eulerian closed indexed walk `C`, at every vertex
  `v` the turn pairs of `C` at `v` form a transition system at `v`: a set of pairings at `v` in
  which every edge incident with `v` lies in exactly one pairing;
* `turningCost_eq_sum_transitionSystem`: if moreover `M` has finitely many vertices, the turning
  cost of `C` is the sum over all vertices `v` of the costs of the turn pairs of `C` at `v`;
* `subdivideTwice_ends_injective`: the twice-subdivided multigraph has no parallel edges;
* `exists_isHamiltonianCycle_of_isEulerian`: if `M` has at least one edge, every Eulerian closed
  indexed walk of `M` yields a Hamiltonian cycle of the line graph of the twice-subdivided
  multigraph whose weight equals the turning cost of the walk;
* `exists_isEulerian_of_isHamiltonianCycle`: every Hamiltonian cycle of that line graph yields an
  Eulerian closed indexed walk of `M` whose turning cost equals the weight of the cycle;
* `exists_isOptimalEulerianCircuit_of_isHamiltonianCycle`: a Hamiltonian cycle of minimum weight
  yields an Eulerian circuit of minimum turning cost, with the same value.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2 and
Theorem 2 (Section 4).
-/

@[expose] public section

open scoped NNRat

namespace SimpleGraph
namespace EdgeIndexedMultigraph

variable {V E : Type*}

/-- **Turning costs on a multigraph.** Turning costs on an edge-indexed multigraph with vertex type
$V$ and edge type $E$ assign to each vertex $v$ and each unordered pair $\{e, f\}$ of edges a
non-negative rational number $w_v(e, f)$. Values at unordered pairs that are not pairings at $v$ are
unconstrained.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Definition 1 (Section
2). -/
abbrev TurningCosts (V E : Type*) : Type _ := V → Sym2 E → ℚ≥0

variable (M : EdgeIndexedMultigraph V E)

/-- **Eulerian multigraph.** An edge-indexed multigraph is Eulerian when its underlying simple graph
is connected (in particular it has a vertex) and every vertex has even degree. The degree of a
vertex is the number of edges incident with it, taken to be $0$ when there are infinitely many, so
for a multigraph with infinitely many edges the condition is not the source's notion of an Eulerian
graph, whose graphs are finite.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
def IsEulerianGraph : Prop :=
  M.underlying.Connected ∧ ∀ v, Even (M.degree v)

/-- **Pairing at a vertex.** A pairing at a vertex $v$ of an edge-indexed multigraph is an unordered
pair $\{e, f\}$ of distinct edges that are both incident with $v$. Since the multigraph has no
loops, the half-edges at $v$ are identified with the edges incident with $v$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Definition 1 (Section
2). -/
def IsPairing (v : V) (s : Sym2 E) : Prop :=
  ∃ e f, s = s(e, f) ∧ e ≠ f ∧ M.Inc v e ∧ M.Inc v f

/-- **Transition system at a vertex.** A transition system at a vertex $v$ of an edge-indexed
multigraph is a finite set $T$ of pairings at $v$ such that every edge incident with $v$ belongs to
exactly one element of $T$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
def IsTransitionSystem (v : V) (T : Finset (Sym2 E)) : Prop :=
  (∀ s ∈ T, M.IsPairing v s) ∧ ∀ e, M.Inc v e → ∃! s, s ∈ T ∧ e ∈ s

namespace IndexedWalk

variable {M}

/-- **Turns of an indexed walk.** Let $p$ be an indexed walk with edge list $e_1, \dots, e_m$ and
vertex list $v_0, v_1, \dots, v_m$. The turns of $p$ are the $m$ pairs $(v_i, \{e_i, e_{i+1}\})$ for
$i = 1, \dots, m$, in this order, where $e_{m+1} = e_1$. For a closed walk these are the pairs of
consecutive edges together with the vertex where they meet, read cyclically: the last turn joins
$e_m$ to $e_1$ at $v_m = v_0$. The empty walk has no turns.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
def turns {u v : V} (p : M.IndexedWalk u v) : List (V × Sym2 E) :=
  p.support.tail.zip ((p.edges.zip (p.edges.rotate 1)).map fun ef => s(ef.1, ef.2))

/-- **Turn pairs of an indexed walk at a vertex.** For an indexed walk $p$ and a vertex $x$, the
turn pairs of $p$ at $x$ form the finite set of the unordered pairs $\{e_i, e_{i+1}\}$ over the
turns $(v_i, \{e_i, e_{i+1}\})$ of $p$ with $v_i = x$. For an Eulerian circuit $C$ the source writes
$T_C(x)$ for this set.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
def transitionSystem [DecidableEq V] [DecidableEq E] {u v : V} (p : M.IndexedWalk u v)
    (x : V) : Finset (Sym2 E) :=
  ((p.turns.filter fun t => t.1 = x).map Prod.snd).toFinset

/-- **Turning cost of an indexed walk.** For turning costs $w$ and an indexed walk $p$ with edge
list $e_1, \dots, e_m$ and vertex list $v_0, \dots, v_m$, the turning cost of $p$ is
$\sum_{i=1}^{m} w_{v_i}(e_i, e_{i+1})$ with $e_{m+1} = e_1$, the sum over the turns of $p$; the
empty walk has turning cost $0$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
def turningCost (w : TurningCosts V E) {u v : V} (p : M.IndexedWalk u v) : ℚ≥0 :=
  (p.turns.map fun t => w t.1 t.2).sum

end IndexedWalk

/-- **Optimal Eulerian circuit.** For turning costs $w$ on an edge-indexed multigraph $M$, a closed
indexed walk $C$ is an optimal Eulerian circuit when $C$ is Eulerian and its turning cost is at most
the turning cost of every Eulerian closed indexed walk of $M$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 1 (Section 2).
-/
def IsOptimalEulerianCircuit (w : TurningCosts V E) {u : V} (p : M.IndexedWalk u u) : Prop :=
  p.IsEulerian ∧ ∀ (u' : V) (q : M.IndexedWalk u' u'), q.IsEulerian →
    p.turningCost w ≤ q.turningCost w

/-- **Half-edge of a multigraph.** A half-edge of an edge-indexed multigraph is a pair $(v, e)$ of a
vertex $v$ and an edge $e$ incident with $v$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
abbrev HalfEdge : Type _ := {p : V × E // M.Inc p.1 p.2}

/-- **Twice-subdivided multigraph.** The twice-subdivided multigraph $G_2$ of an edge-indexed
multigraph $G$ has as vertices the vertices of $G$ and one new vertex for each half-edge of $G$. Its
edges are, for each half-edge $(v, e)$, an edge $e_v$ joining $v$ to the new vertex of $(v, e)$,
and, for each edge $e$ of $G$ with endpoints $u$ and $v$, an edge $e_c$ joining the new vertices of
$(u, e)$ and $(v, e)$. Thus every edge of $G$ is replaced by a path of three edges.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
def subdivideTwice [DecidableEq V] : EdgeIndexedMultigraph (V ⊕ M.HalfEdge) (M.HalfEdge ⊕ E) where
  ends
    | .inl h => s(.inl h.1.1, .inr h)
    | .inr e => (M.ends e).map fun v =>
        if hv : v ∈ M.ends e then .inr ⟨(v, e), (M.inc_iff v e).mpr hv⟩ else .inl v
  loopless := by
    rintro (h | e) x hx
    · rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact Sum.inl_ne_inr (h1.trans h2.symm)
    · change (M.ends e).map _ = s(x, x) at hx
      have hinj : Function.Injective (fun v => if hv : v ∈ M.ends e then
          (Sum.inr ⟨(v, e), (M.inc_iff v e).mpr hv⟩ : V ⊕ M.HalfEdge) else Sum.inl v) := by
        intro v v' h
        by_cases hv : v ∈ M.ends e <;> by_cases hv' : v' ∈ M.ends e <;> simp_all
      have hd : (s(x, x)).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      rw [← hx, Sym2.isDiag_map hinj] at hd
      have hl := M.loopless e
      generalize M.ends e = z at hd hl
      induction z using Sym2.ind with
      | h a b =>
        rw [Sym2.mk_isDiag_iff] at hd
        subst hd
        exact hl a rfl

/-- **Weights on the line graph of the subdivision.** For turning costs $w$ on an edge-indexed
multigraph, the weight of an unordered pair of edges of the twice-subdivided multigraph is
$w_v(e, f)$ for the pair $\{e_v, f_v\}$ of edges at a common original vertex $v$, and $0$ for every
other pair: a pair $e_v, f_u$ with $u \ne v$, a pair containing a middle edge $e_c$, or a pair of
middle edges.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
def lineWeight [DecidableEq V] (w : TurningCosts V E) : Sym2 (M.HalfEdge ⊕ E) → ℚ≥0 :=
  Sym2.lift ⟨fun a b => match a, b with
      | .inl h, .inl h' => if h.1.1 = h'.1.1 then w h.1.1 s(h.1.2, h'.1.2) else 0
      | _, _ => 0, by
    rintro (h | e) (h' | f)
    · by_cases hv : h.1.1 = h'.1.1
      · simp only [hv, ite_true, Sym2.eq_swap]
      · simp only [hv, Ne.symm hv, ite_false]
    all_goals rfl⟩

/-- **Weight of a walk in the line graph of the subdivision.** For turning costs $w$, the weight of
a walk in the line graph of the twice-subdivided multigraph is the sum, over the edges of the walk
counted with multiplicity, of their weights for `lineWeight w`.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 4. -/
def tourWeight [DecidableEq V] (w : TurningCosts V E) {a b : M.HalfEdge ⊕ E}
    (H : M.subdivideTwice.lineGraph.Walk a b) : ℚ≥0 :=
  (H.edges.map (M.lineWeight w)).sum

section Machinery

private theorem sum_range_shift {N : ℕ} {φ : ℕ → ℚ≥0} (hφ : ∀ i, φ (i + N) = φ i) (t : ℕ) :
    ∑ i ∈ Finset.range N, φ (t + i) = ∑ i ∈ Finset.range N, φ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => φ (t + i)) N
    have h2 := Finset.sum_range_succ' (fun i => φ (t + i)) N
    have h0 : φ (t + N) = φ (t + 0) := by rw [Nat.add_zero, hφ]
    rw [h0] at h1
    have h3 : ∑ i ∈ Finset.range N, φ (t + 1 + i) =
        ∑ i ∈ Finset.range N, φ (t + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [show t + 1 + i = t + (i + 1) by omega]
    rw [h3]
    exact add_right_cancel (h2.symm.trans h1)

private theorem sum_range_three_mul (g : ℕ → ℚ≥0) (m : ℕ) :
    ∑ i ∈ Finset.range (3 * m), g i =
      ∑ j ∈ Finset.range m, (g (3 * j) + g (3 * j + 1) + g (3 * j + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private structure CycleSeq {α : Type*} (G : SimpleGraph α) (N : ℕ) (f : ℕ → α) : Prop where
  three_le : 3 ≤ N
  periodic : ∀ i, f (i + N) = f i
  adj : ∀ i, G.Adj (f i) (f (i + 1))
  inj : ∀ i j, i < N → j < N → f i = f j → i = j
  surj : ∀ a, ∃ i < N, f i = a

private theorem CycleSeq.eq_iff {α : Type*} {G : SimpleGraph α} {N : ℕ} {f : ℕ → α}
    (hf : CycleSeq G N f) (i j : ℕ) : f i = f j ↔ i % N = j % N := by
  have hN : 0 < N := by have := hf.three_le; omega
  rw [← Function.Periodic.map_mod_nat hf.periodic i, ← Function.Periodic.map_mod_nat hf.periodic j]
  constructor
  · exact hf.inj _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)
  · intro h
    rw [h]

private theorem CycleSeq.eq_add {α : Type*} {G : SimpleGraph α} {N : ℕ} {f : ℕ → α}
    (hf : CycleSeq G N f) {i j : ℕ} (h : f i = f j) (t : ℕ) : f (i + t) = f (j + t) := by
  rw [hf.eq_iff] at h ⊢
  rw [Nat.add_mod, h, ← Nat.add_mod]

private theorem CycleSeq.ne_add_two {α : Type*} {G : SimpleGraph α} {N : ℕ} {f : ℕ → α}
    (hf : CycleSeq G N f) (i : ℕ) : f i ≠ f (i + 2) := by
  intro h
  rw [hf.eq_iff] at h
  have h3 := hf.three_le
  have h4 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  rw [show i + 2 - i = 2 by omega, Nat.mod_eq_of_lt (by omega)] at h4
  omega

private def seqWalk {α : Type*} (G : SimpleGraph α) (f : ℕ → α)
    (hadj : ∀ i, G.Adj (f i) (f (i + 1))) : (k j : ℕ) → (b : α) → f (j + k) = b → G.Walk (f j) b
  | 0, _, _, hb => Walk.nil.copy rfl hb
  | k + 1, j, b, hb =>
      Walk.cons (hadj j) (seqWalk G f hadj k (j + 1) b (by rw [← hb]; congr 1; omega))

private theorem seqWalk_length {α : Type*} (G : SimpleGraph α) (f : ℕ → α)
    (hadj : ∀ i, G.Adj (f i) (f (i + 1))) (k : ℕ) :
    ∀ (j : ℕ) (b : α) (hb : f (j + k) = b), (seqWalk G f hadj k j b hb).length = k := by
  induction k with
  | zero => intro j b hb; simp [seqWalk]
  | succ k ih => intro j b hb; simp [seqWalk, ih]

private theorem seqWalk_getVert {α : Type*} (G : SimpleGraph α) (f : ℕ → α)
    (hadj : ∀ i, G.Adj (f i) (f (i + 1))) (k : ℕ) :
    ∀ (j : ℕ) (b : α) (hb : f (j + k) = b) (i : ℕ), i ≤ k →
      (seqWalk G f hadj k j b hb).getVert i = f (j + i) := by
  induction k with
  | zero =>
    intro j b hb i hi
    obtain rfl : i = 0 := by omega
    simp [seqWalk]
  | succ k ih =>
    intro j b hb i hi
    cases i with
    | zero => simp [seqWalk]
    | succ i =>
      simp only [seqWalk, Walk.getVert_cons_succ]
      rw [ih (j + 1) b _ i (by omega)]
      congr 1
      omega

private theorem walk_sum_edges {α : Type*} {G : SimpleGraph α} (c : Sym2 α → ℚ≥0) {a b : α}
    (p : G.Walk a b) :
    (p.edges.map c).sum = ∑ i ∈ Finset.range p.length, c s(p.getVert i, p.getVert (i + 1)) := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, ih, Walk.length_cons,
      Finset.sum_range_succ', add_comm]
    simp [Walk.getVert_cons_succ]

private theorem CycleSeq.exists_isHamiltonianCycle {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {N : ℕ}
    {f : ℕ → α} (hf : CycleSeq G N f) :
    ∃ H : G.Walk (f 0) (f 0), H.IsHamiltonianCycle ∧
      ∀ c : Sym2 α → ℚ≥0, (H.edges.map c).sum = ∑ i ∈ Finset.range N, c s(f i, f (i + 1)) := by
  have hN := hf.three_le
  have hb : f (1 + (N - 1)) = f 0 := by
    rw [show 1 + (N - 1) = 0 + N by omega, hf.periodic]
  set Q := seqWalk G f hf.adj (N - 1) 1 (f 0) hb with hQ
  have hQlen : Q.length = N - 1 := seqWalk_length G f hf.adj (N - 1) 1 (f 0) hb
  have hQv : ∀ i ≤ N - 1, Q.getVert i = f (1 + i) := fun i hi =>
    seqWalk_getVert G f hf.adj (N - 1) 1 (f 0) hb i hi
  set H : G.Walk (f 0) (f 0) := Walk.cons (hf.adj 0) Q with hH
  have hHv : ∀ i ≤ N, H.getVert i = f i := by
    intro i hi
    cases i with
    | zero => simp [H]
    | succ i =>
      rw [hH, Walk.getVert_cons_succ, hQv i (by omega)]
      congr 1
      omega
  have hHlen : H.length = N := by
    rw [hH, Walk.length_cons, hQlen]
    omega
  refine ⟨H, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    constructor
    · rw [hH, Walk.cons_isCycle_iff]
      constructor
      · rw [← Walk.IsPath.getVert_injOn_iff]
        intro i hi k hk hik
        simp only [Set.mem_ofPred_eq, hQlen] at hi hk
        rw [hQv i hi, hQv k hk, hf.eq_iff] at hik
        have := Nat.mod_injOn_Ico 1 N (by simp only [Finset.coe_Ico, Set.mem_Ico]; omega)
          (by simp only [Finset.coe_Ico, Set.mem_Ico]; omega) hik
        omega
      · intro hmem
        rw [Walk.mk_mem_edges_iff_exists] at hmem
        obtain ⟨i, hi, heq⟩ := hmem
        rw [hQlen] at hi
        rw [hQv i (by omega), hQv (i + 1) (by omega)] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hf.eq_iff, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h1
          omega
        · rw [hf.eq_iff, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          rw [hf.eq_iff, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h2
          omega
    · intro v
      obtain ⟨i, hi, rfl⟩ := hf.surj v
      rw [← hHv i hi.le]
      exact Walk.getVert_mem_support _ _
  · intro c
    rw [walk_sum_edges, hHlen]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hHv i hi.le, hHv (i + 1) hi]

private theorem cycleSeq_of_isHamiltonianCycle {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {a : α}
    {H : G.Walk a a} (hH : H.IsHamiltonianCycle) :
    CycleSeq G H.length (fun i => H.getVert (i % H.length)) ∧ ∀ c : Sym2 α → ℚ≥0,
      (H.edges.map c).sum = ∑ i ∈ Finset.range H.length,
        c s(H.getVert (i % H.length), H.getVert ((i + 1) % H.length)) := by
  have h3 := hH.isCycle.three_le_length
  set N := H.length with hNdef
  have hsucc : ∀ i, H.getVert ((i + 1) % N) = H.getVert (i % N + 1) := by
    intro i
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega)]
    rcases Nat.lt_or_ge (i % N + 1) N with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
    · have hlt : i % N < N := Nat.mod_lt _ (by omega)
      rw [show i % N + 1 = N by omega, Nat.mod_self, Walk.getVert_zero, hNdef,
        Walk.getVert_length]
  refine ⟨⟨h3, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [Nat.add_mod_right]
  · intro i
    rw [hsucc]
    exact H.adj_getVert_succ (Nat.mod_lt _ (by omega))
  · intro i j hi hj hij
    simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
    exact hH.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
  · intro v
    obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (hH.mem_support v)
    rcases Nat.lt_or_ge i N with hlt | hge
    · exact ⟨i, hlt, by simp only [Nat.mod_eq_of_lt hlt, hi]⟩
    · refine ⟨0, by omega, ?_⟩
      simp only [Nat.zero_mod, Walk.getVert_zero]
      rw [← hi, show i = N by omega, hNdef, Walk.getVert_length]
  · intro c
    rw [walk_sum_edges]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hsucc, Nat.mod_eq_of_lt hi]

section Circuits

variable {M}

private structure CircuitSeq (M : EdgeIndexedMultigraph V E) (m : ℕ) (x : ℕ → V) (e : ℕ → E) :
    Prop where
  pos : 0 < m
  x_periodic : ∀ j, x (j + m) = x j
  e_periodic : ∀ j, e (j + m) = e j
  ends_eq : ∀ j, M.ends (e j) = s(x j, x (j + 1))
  inj : ∀ i j, i < m → j < m → e i = e j → i = j
  surj : ∀ f, ∃ j < m, e j = f

private theorem CircuitSeq.x_ne_succ {m : ℕ} {x : ℕ → V} {e : ℕ → E}
    (hc : CircuitSeq M m x e) (j : ℕ) : x j ≠ x (j + 1) := by
  intro h
  exact M.loopless (e j) (x j) (by rw [hc.ends_eq, ← h])

private theorem CircuitSeq.e_eq_iff {m : ℕ} {x : ℕ → V} {e : ℕ → E}
    (hc : CircuitSeq M m x e) (i j : ℕ) : e i = e j ↔ i % m = j % m := by
  rw [← Function.Periodic.map_mod_nat hc.e_periodic i,
    ← Function.Periodic.map_mod_nat hc.e_periodic j]
  constructor
  · exact hc.inj _ _ (Nat.mod_lt _ hc.pos) (Nat.mod_lt _ hc.pos)
  · intro h
    rw [h]

private theorem CircuitSeq.two_le {m : ℕ} {x : ℕ → V} {e : ℕ → E}
    (hc : CircuitSeq M m x e) : 2 ≤ m := by
  by_contra h
  have hm : m = 1 := by have := hc.pos; omega
  apply hc.x_ne_succ 0
  have := hc.x_periodic 0
  rw [hm] at this
  exact this.symm

private theorem CircuitSeq.e_ne_succ {m : ℕ} {x : ℕ → V} {e : ℕ → E}
    (hc : CircuitSeq M m x e) (j : ℕ) : e j ≠ e (j + 1) := by
  intro h
  rw [hc.e_eq_iff] at h
  have h2 := hc.two_le
  have h4 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  rw [show j + 1 - j = 1 by omega, Nat.mod_eq_of_lt (by omega)] at h4
  omega

private def liftSeq (x : ℕ → V) (e : ℕ → E) (hx : ∀ j, M.ends (e j) = s(x j, x (j + 1)))
    (i : ℕ) : M.HalfEdge ⊕ E :=
  if i % 3 = 0 then .inl ⟨(x (i / 3), e (i / 3)), by simp [Inc, hx]⟩
  else if i % 3 = 1 then .inr (e (i / 3))
  else .inl ⟨(x (i / 3 + 1), e (i / 3)), by simp [Inc, hx]⟩

private theorem liftSeq_three_mul (x : ℕ → V) (e : ℕ → E)
    (hx : ∀ j, M.ends (e j) = s(x j, x (j + 1))) (j : ℕ) :
    liftSeq x e hx (3 * j) = .inl ⟨(x j, e j), by simp [Inc, hx]⟩ := by
  have h1 : 3 * j % 3 = 0 := by omega
  have h2 : 3 * j / 3 = j := by omega
  simp only [liftSeq, h1, h2, ite_true]

private theorem liftSeq_three_mul_add_one (x : ℕ → V) (e : ℕ → E)
    (hx : ∀ j, M.ends (e j) = s(x j, x (j + 1))) (j : ℕ) :
    liftSeq x e hx (3 * j + 1) = .inr (e j) := by
  have h1 : (3 * j + 1) % 3 = 1 := by omega
  have h2 : (3 * j + 1) / 3 = j := by omega
  simp only [liftSeq, h1, h2]
  simp

private theorem liftSeq_three_mul_add_two (x : ℕ → V) (e : ℕ → E)
    (hx : ∀ j, M.ends (e j) = s(x j, x (j + 1))) (j : ℕ) :
    liftSeq x e hx (3 * j + 2) = .inl ⟨(x (j + 1), e j), by simp [Inc, hx]⟩ := by
  have h1 : (3 * j + 2) % 3 = 2 := by omega
  have h2 : (3 * j + 2) / 3 = j := by omega
  simp only [liftSeq, h1, h2]
  simp

end Circuits

private theorem subdivideTwice_inc_inl [DecidableEq V] (y : V ⊕ M.HalfEdge) (h : M.HalfEdge) :
    M.subdivideTwice.Inc y (.inl h) ↔ y = .inl h.1.1 ∨ y = .inr h := by
  change y ∈ s(.inl h.1.1, .inr h) ↔ _
  rw [Sym2.mem_iff]

private theorem subdivideTwice_inc_inr [DecidableEq V] (y : V ⊕ M.HalfEdge) (e : E) :
    M.subdivideTwice.Inc y (.inr e) ↔ ∃ h : M.HalfEdge, h.1.2 = e ∧ y = .inr h := by
  change y ∈ (M.ends e).map _ ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨(v, e), (M.inc_iff v e).mpr hv⟩, rfl, by simp [hv]⟩
  · rintro ⟨⟨⟨v, e'⟩, hv⟩, he, rfl⟩
    simp only at he
    subst he
    exact ⟨v, (M.inc_iff v _).mp hv, by simp [(M.inc_iff v _).mp hv]⟩

/-- **Adjacency of half-edges in the line graph of the subdivision.** Let $M$ be an edge-indexed
multigraph. In the line graph of its twice-subdivided multigraph, the edges $e_u$ and $f_v$ coming
from half-edges $(u, e)$ and $(v, f)$ are adjacent if and only if the two half-edges are distinct
and $u = v$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
theorem lineGraph_subdivideTwice_adj_inl_inl [DecidableEq V] {h h' : M.HalfEdge} :
    M.subdivideTwice.lineGraph.Adj (.inl h) (.inl h') ↔ h ≠ h' ∧ h.1.1 = h'.1.1 := by
  rw [lineGraph_adj]
  simp only [subdivideTwice_inc_inl, ne_eq, Sum.inl.injEq]
  constructor
  · rintro ⟨hne, y, h1, h2⟩
    refine ⟨hne, ?_⟩
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp_all
  · rintro ⟨hne, hv⟩
    exact ⟨hne, .inl h.1.1, Or.inl rfl, Or.inl (by rw [hv])⟩

/-- **Adjacency of a half-edge and a middle edge in the line graph of the subdivision.** Let $M$ be
an edge-indexed multigraph. In the line graph of its twice-subdivided multigraph, the edge $e_u$ of
a half-edge $(u, e)$ is adjacent to the middle edge $f_c$ of an edge $f$ if and only if $e = f$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
theorem lineGraph_subdivideTwice_adj_inl_inr [DecidableEq V] {h : M.HalfEdge} {e : E} :
    M.subdivideTwice.lineGraph.Adj (.inl h) (.inr e) ↔ h.1.2 = e := by
  rw [lineGraph_adj]
  simp only [subdivideTwice_inc_inl, subdivideTwice_inc_inr]
  constructor
  · rintro ⟨-, y, h1, h', he, rfl⟩
    rcases h1 with h1 | h1
    · exact absurd h1 Sum.inr_ne_inl
    · rw [Sum.inr.injEq] at h1
      rw [← h1]
      exact he
  · rintro rfl
    exact ⟨Sum.inl_ne_inr, .inr h, Or.inr rfl, h, rfl, rfl⟩

/-- **Adjacency of a middle edge and a half-edge in the line graph of the subdivision.** Let $M$ be
an edge-indexed multigraph. In the line graph of its twice-subdivided multigraph, the middle edge
$f_c$ of an edge $f$ is adjacent to the edge $e_u$ of a half-edge $(u, e)$ if and only if $e = f$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
theorem lineGraph_subdivideTwice_adj_inr_inl [DecidableEq V] {h : M.HalfEdge} {e : E} :
    M.subdivideTwice.lineGraph.Adj (.inr e) (.inl h) ↔ h.1.2 = e := by
  rw [M.subdivideTwice.lineGraph.adj_comm]
  exact M.lineGraph_subdivideTwice_adj_inl_inr

/-- **Middle edges are not adjacent in the line graph of the subdivision.** Let $M$ be an
edge-indexed multigraph. In the line graph of its twice-subdivided multigraph, no two middle edges
$e_c$ and $f_c$ are adjacent.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
theorem not_lineGraph_subdivideTwice_adj_inr_inr [DecidableEq V] {e f : E} :
    ¬ M.subdivideTwice.lineGraph.Adj (.inr e) (.inr f) := by
  rw [lineGraph_adj]
  simp only [subdivideTwice_inc_inr]
  rintro ⟨hne, y, ⟨h, he, rfl⟩, h', hf, hy⟩
  rw [Sum.inr.injEq] at hy
  subst hy
  exact hne (by rw [← he, ← hf])

/-- **Weight of a pair of half-edges.** For turning costs $w$ on an edge-indexed multigraph, the
weight of the pair of edges $e_u, f_v$ of the twice-subdivided multigraph coming from half-edges
$(u, e)$ and $(v, f)$ is $w_u(e, f)$ when $u = v$ and $0$ otherwise.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
theorem lineWeight_inl_inl [DecidableEq V] (w : TurningCosts V E) (h h' : M.HalfEdge) :
    M.lineWeight w s(.inl h, .inl h') =
      if h.1.1 = h'.1.1 then w h.1.1 s(h.1.2, h'.1.2) else 0 :=
  rfl

/-- **Weight of a half-edge and a middle edge.** For turning costs $w$ on an edge-indexed
multigraph, the weight of the pair formed by the edge $e_u$ of a half-edge and a middle edge $f_c$
of the twice-subdivided multigraph is $0$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
theorem lineWeight_inl_inr [DecidableEq V] (w : TurningCosts V E) (h : M.HalfEdge) (e : E) :
    M.lineWeight w s(.inl h, .inr e) = 0 :=
  rfl

/-- **Weight of a middle edge and a half-edge.** For turning costs $w$ on an edge-indexed
multigraph, the weight of the pair formed by a middle edge $f_c$ and the edge $e_u$ of a half-edge
of the twice-subdivided multigraph is $0$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
theorem lineWeight_inr_inl [DecidableEq V] (w : TurningCosts V E) (h : M.HalfEdge) (e : E) :
    M.lineWeight w s(.inr e, .inl h) = 0 :=
  rfl

section Circuits2

variable {M}

private theorem CircuitSeq.cycleSeq [DecidableEq V] {m : ℕ} {x : ℕ → V} {e : ℕ → E}
    (hc : CircuitSeq M m x e) :
    CycleSeq M.subdivideTwice.lineGraph (3 * m) (liftSeq x e hc.ends_eq) := by
  have h2 := hc.two_le
  have hrep : ∀ i, ∃ j r, r < 3 ∧ i = 3 * j + r := fun i =>
    ⟨i / 3, i % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 3).symm⟩
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, r, hr, rfl⟩ := hrep i
    rw [show 3 * j + r + 3 * m = 3 * (j + m) + r by ring]
    interval_cases r
    · simp only [Nat.add_zero, liftSeq_three_mul, hc.x_periodic, hc.e_periodic]
    · simp only [liftSeq_three_mul_add_one, hc.e_periodic]
    · simp only [liftSeq_three_mul_add_two, hc.e_periodic,
        show j + m + 1 = j + 1 + m by omega, hc.x_periodic]
  · intro i
    obtain ⟨j, r, hr, rfl⟩ := hrep i
    interval_cases r
    · rw [Nat.add_zero, liftSeq_three_mul, liftSeq_three_mul_add_one,
        lineGraph_subdivideTwice_adj_inl_inr]
    · rw [show 3 * j + 1 + 1 = 3 * j + 2 by ring, liftSeq_three_mul_add_one,
        liftSeq_three_mul_add_two, lineGraph_subdivideTwice_adj_inr_inl]
    · rw [show 3 * j + 2 + 1 = 3 * (j + 1) by ring, liftSeq_three_mul_add_two,
        liftSeq_three_mul, lineGraph_subdivideTwice_adj_inl_inl]
      refine ⟨?_, rfl⟩
      intro h
      exact hc.e_ne_succ j (congrArg (fun h : M.HalfEdge => h.1.2) h)
  · intro i k hi hk hik
    obtain ⟨j, r, hr, rfl⟩ := hrep i
    obtain ⟨l, t, ht, rfl⟩ := hrep k
    interval_cases r <;> interval_cases t <;>
      simp only [Nat.add_zero, liftSeq_three_mul, liftSeq_three_mul_add_one,
        liftSeq_three_mul_add_two, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hik
    all_goals try (have hik := congrArg Subtype.val hik; simp only [Prod.mk.injEq] at hik)
    all_goals first
      | (have := hc.inj j l (by omega) (by omega) hik; omega)
      | (have := hc.inj j l (by omega) (by omega) hik.2; omega)
      | (have := hc.inj j l (by omega) (by omega) hik.2
         subst this
         exact absurd hik.1 (hc.x_ne_succ j))
      | (have := hc.inj j l (by omega) (by omega) hik.2
         subst this
         exact absurd hik.1.symm (hc.x_ne_succ j))
  · rintro (⟨⟨v, f⟩, hv⟩ | f)
    · obtain ⟨j, hj, rfl⟩ := hc.surj f
      have hv' : v ∈ M.ends (e j) := (M.inc_iff v (e j)).mp hv
      rw [hc.ends_eq, Sym2.mem_iff] at hv'
      rcases hv' with rfl | rfl
      · exact ⟨3 * j, by omega, by rw [liftSeq_three_mul]⟩
      · exact ⟨3 * j + 2, by omega, by rw [liftSeq_three_mul_add_two]⟩
    · obtain ⟨j, hj, rfl⟩ := hc.surj f
      exact ⟨3 * j + 1, by omega, liftSeq_three_mul_add_one x e hc.ends_eq j⟩

private theorem CircuitSeq.sum_lineWeight [DecidableEq V] (w : TurningCosts V E) {m : ℕ}
    {x : ℕ → V} {e : ℕ → E} (hc : CircuitSeq M m x e) :
    ∑ i ∈ Finset.range (3 * m),
        M.lineWeight w s(liftSeq x e hc.ends_eq i, liftSeq x e hc.ends_eq (i + 1)) =
      ∑ j ∈ Finset.range m, w (x (j + 1)) s(e j, e (j + 1)) := by
  rw [sum_range_three_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [liftSeq_three_mul, liftSeq_three_mul_add_one, show 3 * j + 1 + 1 = 3 * j + 2 by ring,
    liftSeq_three_mul_add_two, show 3 * j + 2 + 1 = 3 * (j + 1) by ring, liftSeq_three_mul,
    lineWeight_inl_inr, lineWeight_inr_inl, lineWeight_inl_inl]
  simp

end Circuits2

section Shape

variable {M}

private theorem ends_eq_of_halfEdges {h₁ h₂ : M.HalfEdge} (he : h₁.1.2 = h₂.1.2)
    (hne : h₁ ≠ h₂) : M.ends h₁.1.2 = s(h₁.1.1, h₂.1.1) := by
  have hv : h₁.1.1 ≠ h₂.1.1 := by
    intro hv
    exact hne (Subtype.ext (Prod.ext hv he))
  have h1 : h₁.1.1 ∈ M.ends h₁.1.2 := (M.inc_iff _ _).mp h₁.2
  have h2 : h₂.1.1 ∈ M.ends h₁.1.2 := by
    rw [he]
    exact (M.inc_iff _ _).mp h₂.2
  exact (Sym2.mem_and_mem_iff hv).mp ⟨h1, h2⟩

private theorem halfEdge_eq_or_eq {h₁ h₂ h₃ : M.HalfEdge} (he : h₁.1.2 = h₂.1.2)
    (he' : h₃.1.2 = h₁.1.2) (hne : h₁ ≠ h₂) : h₃ = h₁ ∨ h₃ = h₂ := by
  have hends := ends_eq_of_halfEdges he hne
  have h3 : h₃.1.1 ∈ M.ends h₁.1.2 := by
    rw [← he']
    exact (M.inc_iff _ _).mp h₃.2
  rw [hends, Sym2.mem_iff] at h3
  rcases h3 with h3 | h3
  · exact Or.inl (Subtype.ext (Prod.ext h3 he'))
  · exact Or.inr (Subtype.ext (Prod.ext h3 (he'.trans he)))

private theorem CycleSeq.center [DecidableEq V] {N : ℕ} {f : ℕ → M.HalfEdge ⊕ E}
    (hf : CycleSeq M.subdivideTwice.lineGraph N f) {i : ℕ} {c : E} (hc : f (i + 1) = .inr c) :
    ∃ h₁ h₂ : M.HalfEdge, f i = .inl h₁ ∧ f (i + 2) = .inl h₂ ∧ h₁.1.2 = c ∧ h₂.1.2 = c ∧
      h₁ ≠ h₂ := by
  have a1 := hf.adj i
  have a2 := hf.adj (i + 1)
  rw [hc] at a1 a2
  rw [show i + 1 + 1 = i + 2 by omega] at a2
  rcases hfi : f i with h₁ | d
  · rcases hfi2 : f (i + 2) with h₂ | d
    · rw [hfi] at a1
      rw [hfi2] at a2
      refine ⟨h₁, h₂, rfl, rfl, M.lineGraph_subdivideTwice_adj_inl_inr.mp a1,
        M.lineGraph_subdivideTwice_adj_inr_inl.mp a2, ?_⟩
      rintro rfl
      exact hf.ne_add_two i (hfi.trans hfi2.symm)
    · rw [hfi2] at a2
      exact absurd a2 M.not_lineGraph_subdivideTwice_adj_inr_inr
  · rw [hfi] at a1
    exact absurd a1 M.not_lineGraph_subdivideTwice_adj_inr_inr

private theorem CycleSeq.inl_next [DecidableEq V] {N : ℕ} {f : ℕ → M.HalfEdge ⊕ E}
    (hf : CycleSeq M.subdivideTwice.lineGraph N f) {i : ℕ} {h : M.HalfEdge}
    (hi : f i = .inl h) : f (i + 1) = .inr h.1.2 ∨ f (i + N - 1) = .inr h.1.2 := by
  have hN := hf.three_le
  obtain ⟨j, -, hj⟩ := hf.surj (.inr h.1.2)
  have hj' : f (j + N - 1 + 1) = .inr h.1.2 := by
    rw [show j + N - 1 + 1 = j + N by omega, hf.periodic, hj]
  obtain ⟨h₁, h₂, e1, e2, c1, c2, hne⟩ := hf.center hj'
  rcases halfEdge_eq_or_eq (c1.trans c2.symm) c1.symm hne with hh | hh
  · subst hh
    left
    rw [hf.eq_add (hi.trans e1.symm) 1, hj']
  · subst hh
    right
    rw [show i + N - 1 = i + (N - 1) by omega, hf.eq_add (hi.trans e2.symm) (N - 1),
      show j + N - 1 + 2 + (N - 1) = j + N - 1 + 1 + N by omega, hf.periodic, hj']

private theorem CycleSeq.exists_circuitSeq [DecidableEq V] {N : ℕ} {f : ℕ → M.HalfEdge ⊕ E}
    (hf : CycleSeq M.subdivideTwice.lineGraph N f) :
    ∃ (m : ℕ) (x : ℕ → V) (e : ℕ → E) (hc : CircuitSeq M m x e), N = 3 * m ∧
      ∃ t, ∀ i, f (t + i) = liftSeq x e hc.ends_eq i := by
  have hN := hf.three_le
  obtain ⟨j0, -, hj0⟩ := hf.surj (.inr (Sum.elim (fun h : M.HalfEdge => h.1.2) id (f 0)))
  obtain ⟨t, ht⟩ : ∃ t, t = j0 + N - 1 := ⟨_, rfl⟩
  have ht1 : f (t + 1) = .inr (Sum.elim (fun h : M.HalfEdge => h.1.2) id (f 0)) := by
    rw [ht, show j0 + N - 1 + 1 = j0 + N by omega, hf.periodic, hj0]
  obtain ⟨a0, -, ha0, -, ha0e, -, -⟩ := hf.center ht1
  have step : ∀ k, ∃ a : M.HalfEdge, f (t + 3 * k) = .inl a ∧
      f (t + 3 * k + 1) = .inr a.1.2 := by
    intro k
    induction k with
    | zero => exact ⟨a0, by simpa using ha0, by rw [Nat.mul_zero, Nat.add_zero, ht1, ha0e]⟩
    | succ k ih =>
      obtain ⟨a, ha, ha1⟩ := ih
      obtain ⟨h₁, b, -, hb, -, hbe, -⟩ := hf.center ha1
      have hadj := hf.adj (t + 3 * k + 2)
      rw [hb] at hadj
      rcases hnext : f (t + 3 * k + 2 + 1) with a' | d
      · refine ⟨a', rfl, ?_⟩
        rcases hf.inl_next hnext with h4 | h4
        · exact h4
        · exfalso
          rw [show t + 3 * k + 2 + 1 + N - 1 = t + 3 * k + 2 + N by omega, hf.periodic,
            hb] at h4
          exact Sum.inl_ne_inr h4
      · exfalso
        rw [hnext, M.lineGraph_subdivideTwice_adj_inl_inr] at hadj
        apply hf.ne_add_two (t + 3 * k + 1)
        rw [ha1, show t + 3 * k + 1 + 2 = t + 3 * k + 2 + 1 by ring, hnext, ← hadj, hbe]
  have triple : ∀ k, ∃ a b : M.HalfEdge, f (t + 3 * k) = .inl a ∧
      f (t + 3 * k + 1) = .inr a.1.2 ∧ f (t + 3 * k + 2) = .inl b ∧ b.1.2 = a.1.2 ∧
      a ≠ b := by
    intro k
    obtain ⟨a, ha, ha1⟩ := step k
    obtain ⟨h₁, b, h1, hb, _, hbe, hne⟩ := hf.center ha1
    rw [ha] at h1
    obtain rfl : a = h₁ := Sum.inl.inj h1
    exact ⟨a, b, ha, ha1, hb, hbe, hne⟩
  have hmod : N % 3 = 0 := by
    rcases (by omega : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2) with h | h | h
    · exact h
    · exfalso
      obtain ⟨a, b, -, ha1, -⟩ := triple (N / 3)
      rw [show t + 3 * (N / 3) + 1 = t + N by omega, hf.periodic, ha0] at ha1
      exact Sum.inl_ne_inr ha1
    · exfalso
      obtain ⟨a, b, ha, -⟩ := triple (N / 3 + 1)
      rw [show t + 3 * (N / 3 + 1) = t + 1 + N by omega, hf.periodic, ht1] at ha
      exact Sum.inl_ne_inr ha.symm
  obtain ⟨m, hm⟩ : ∃ m, N = 3 * m := ⟨N / 3, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → V, ∀ k,
      x k = Sum.elim (fun h : M.HalfEdge => h.1.1) (fun _ => a0.1.1) (f (t + 3 * k)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → E, ∀ k,
      e k = Sum.elim (fun h : M.HalfEdge => h.1.2) id (f (t + 3 * k + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hxa : ∀ k (a : M.HalfEdge), f (t + 3 * k) = .inl a → x k = a.1.1 := by
    intro k a ha
    rw [hx, ha]
    rfl
  have hea : ∀ k (a : M.HalfEdge), f (t + 3 * k + 1) = .inr a.1.2 → e k = a.1.2 := by
    intro k a ha
    rw [he, ha]
    rfl
  have link : ∀ k (b : M.HalfEdge), f (t + 3 * k + 2) = .inl b → b.1.1 = x (k + 1) := by
    intro k b hb
    obtain ⟨a', -, ha', -⟩ := triple (k + 1)
    have hadj := hf.adj (t + 3 * k + 2)
    rw [hb, show t + 3 * k + 2 + 1 = t + 3 * (k + 1) by ring, ha',
      M.lineGraph_subdivideTwice_adj_inl_inl] at hadj
    rw [hxa (k + 1) a' ha', hadj.2]
  have hshift : ∀ i, ∃ i' < N, f (t + i') = f i := by
    intro i
    have h1 : t + (i + (N - t % N)) = i + N * (t / N + 1) := by
      have h2 := Nat.div_add_mod t N
      have h3 := Nat.mod_lt t (show 0 < N by omega)
      rw [Nat.mul_succ]
      generalize N * (t / N) = P at *
      generalize t % N = r at *
      omega
    refine ⟨(i + (N - t % N)) % N, Nat.mod_lt _ (by omega), ?_⟩
    rw [hf.eq_iff, Nat.add_mod_mod, h1, Nat.add_mul_mod_self_left]
  have hm0 : 0 < m := by omega
  have hc : CircuitSeq M m x e := by
    refine ⟨hm0, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [hx, hx, show t + 3 * (k + m) = t + 3 * k + N by omega, hf.periodic]
    · intro k
      rw [he, he, show t + 3 * (k + m) + 1 = t + 3 * k + 1 + N by omega, hf.periodic]
    · intro k
      obtain ⟨a, b, ha, ha1, hb, hbe, hne⟩ := triple k
      rw [hea k a ha1, hxa k a ha, ← link k b hb]
      exact ends_eq_of_halfEdges hbe.symm hne
    · intro i k hi hk hik
      obtain ⟨a, -, -, ha1, -⟩ := triple i
      obtain ⟨b, -, -, hb1, -⟩ := triple k
      rw [hea i a ha1, hea k b hb1] at hik
      have hfe : f (t + (3 * i + 1)) = f (t + (3 * k + 1)) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, ha1, hb1, hik]
      rw [hf.eq_iff] at hfe
      have hmod2 := Nat.ModEq.add_left_cancel' t hfe
      unfold Nat.ModEq at hmod2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod2
      omega
    · intro c
      obtain ⟨i₀, -, hfi₀⟩ := hf.surj (.inr c)
      obtain ⟨i', hi', hfi'⟩ := hshift i₀
      rw [hfi₀] at hfi'
      obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ i' = 3 * k + r :=
        ⟨i' / 3, i' % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i' 3).symm⟩
      obtain ⟨a, b, ha, ha1, hb, -⟩ := triple k
      interval_cases r
      · rw [Nat.add_zero, ha] at hfi'
        exact absurd hfi' Sum.inl_ne_inr
      · refine ⟨k, by omega, ?_⟩
        rw [← Nat.add_assoc, ha1] at hfi'
        rw [hea k a ha1, Sum.inr.inj hfi']
      · rw [← Nat.add_assoc, hb] at hfi'
        exact absurd hfi' Sum.inl_ne_inr
  refine ⟨m, x, e, hc, hm, t, fun i => ?_⟩
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ i = 3 * k + r :=
    ⟨i / 3, i % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 3).symm⟩
  obtain ⟨a, b, ha, ha1, hb, hbe, -⟩ := triple k
  interval_cases r
  · rw [Nat.add_zero, liftSeq_three_mul, ha]
    exact congrArg Sum.inl (Subtype.ext (Prod.ext (hxa k a ha).symm (hea k a ha1).symm))
  · rw [liftSeq_three_mul_add_one, ← Nat.add_assoc, ha1, hea k a ha1]
  · rw [liftSeq_three_mul_add_two, ← Nat.add_assoc, hb]
    exact congrArg Sum.inl (Subtype.ext (Prod.ext (link k b hb) (hbe.trans (hea k a ha1).symm)))

end Shape

end Machinery

section Walks

variable {M}

namespace IndexedWalk

private theorem length_support {u v : V} (p : M.IndexedWalk u v) :
    p.support.length = p.edges.length + 1 := by
  induction p with
  | nil => rfl
  | cons e he p ih => simp [ih]

private theorem support_getD_zero {u v : V} (p : M.IndexedWalk u v) (d : V) :
    p.support.getD 0 d = u := by
  cases p <;> rfl

private theorem support_getD_length {u v : V} (p : M.IndexedWalk u v) (d : V) :
    p.support.getD p.edges.length d = v := by
  induction p with
  | nil => rfl
  | cons e he p ih => simpa using ih

private theorem ends_getD {u v : V} (p : M.IndexedWalk u v) (d : E) (dv : V) :
    ∀ j < p.edges.length,
      M.ends (p.edges.getD j d) = s(p.support.getD j dv, p.support.getD (j + 1) dv) := by
  induction p with
  | nil => intro j hj; simp at hj
  | @cons a b c e he p ih =>
    intro j hj
    cases j with
    | zero =>
      rw [edges_cons, support_cons, List.getD_cons_zero, List.getD_cons_zero, List.getD_cons_succ,
        support_getD_zero, he]
    | succ j =>
      simp only [edges_cons, support_cons, List.getD_cons_succ]
      exact ih j (by simp at hj; omega)

private theorem turns_eq {u v : V} (p : M.IndexedWalk u v) (d : E) :
    p.turns = (List.range p.edges.length).map fun j =>
      (p.support.getD (j + 1) u,
        s(p.edges.getD j d, p.edges.getD ((j + 1) % p.edges.length) d)) := by
  have hlen := length_support p
  apply List.ext_getElem
  · simp [turns, hlen]
  · intro j h1 h2
    have hj : j < p.edges.length := by simpa using h2
    have hj' : (j + 1) % p.edges.length < p.edges.length := Nat.mod_lt _ (by omega)
    simp only [turns, List.getElem_zip, List.getElem_map, List.getElem_tail, List.getElem_rotate,
      List.getElem_range]
    rw [List.getD_eq_getElem p.support u (show j + 1 < p.support.length by omega),
      List.getD_eq_getElem p.edges d hj, List.getD_eq_getElem p.edges d hj']

private theorem turningCost_eq_sum (w : TurningCosts V E) {u v : V} (p : M.IndexedWalk u v)
    (d : E) : p.turningCost w = ∑ j ∈ Finset.range p.edges.length,
      w (p.support.getD (j + 1) u)
        s(p.edges.getD j d, p.edges.getD ((j + 1) % p.edges.length) d) := by
  rw [turningCost, turns_eq p d, List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

end IndexedWalk

private theorem succ_mod_cases {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (j + 1) % m = j % m + 1 ∨ (j % m + 1 = m ∧ (j + 1) % m = 0) := by
  have h := Nat.mod_lt j hm
  rcases Nat.lt_or_ge (j % m + 1) m with hlt | hge
  · left
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt hlt]
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.add_mod]
    rcases (by omega : m = 1 ∨ 1 < m) with rfl | h1
    · simp [Nat.mod_one]
    · rw [Nat.mod_eq_of_lt h1, show j % m + 1 = m by omega, Nat.mod_self]

private theorem circuitSeq_of_isEulerian {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian)
    (d : E) (hne : 0 < p.edges.length) :
    CircuitSeq M p.edges.length (fun j => p.support.getD (j % p.edges.length) u)
      (fun j => p.edges.getD (j % p.edges.length) d) := by
  have hsupp : ∀ j, p.support.getD (j % p.edges.length + 1) u =
      p.support.getD ((j + 1) % p.edges.length) u := by
    intro j
    rcases succ_mod_cases hne j with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2, IndexedWalk.support_getD_zero, IndexedWalk.support_getD_length]
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [Nat.add_mod_right]
  · intro j
    simp only [Nat.add_mod_right]
  · intro j
    rw [IndexedWalk.ends_getD p d u _ (Nat.mod_lt _ hne), hsupp]
  · intro i j hi hj hij
    simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    exact (List.Nodup.getElem_inj_iff (hp.1 : p.edges.Nodup)).mp hij
  · intro f
    obtain ⟨j, hj, hjf⟩ := List.mem_iff_getElem.mp (hp.2 f)
    refine ⟨j, hj, ?_⟩
    simp only [Nat.mod_eq_of_lt hj]
    rw [List.getD_eq_getElem _ _ hj, hjf]

private theorem turningCost_eq_of_circuit (w : TurningCosts V E) {u : V} (p : M.IndexedWalk u u)
    (d : E) :
    p.turningCost w = ∑ j ∈ Finset.range p.edges.length,
      w (p.support.getD ((j + 1) % p.edges.length) u)
        s(p.edges.getD (j % p.edges.length) d, p.edges.getD ((j + 1) % p.edges.length) d) := by
  rw [IndexedWalk.turningCost_eq_sum w p d]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Nat.mod_eq_of_lt hj]
  rcases Nat.lt_or_ge (j + 1) p.edges.length with h | h
  · rw [Nat.mod_eq_of_lt h]
  · rw [show j + 1 = p.edges.length by omega, Nat.mod_self, IndexedWalk.support_getD_length,
      IndexedWalk.support_getD_zero]

private def walkFrom (x : ℕ → V) (e : ℕ → E) (hx : ∀ j, M.ends (e j) = s(x j, x (j + 1))) :
    (k j : ℕ) → (b : V) → x (j + k) = b → M.IndexedWalk (x j) b
  | 0, j, _, hb => Eq.rec (motive := fun b _ => M.IndexedWalk (x j) b) (IndexedWalk.nil (x j)) hb
  | k + 1, j, b, hb => IndexedWalk.cons (e j) (hx j)
      (walkFrom x e hx k (j + 1) b (by rw [← hb]; congr 1; omega))

private theorem walkFrom_edges (x : ℕ → V) (e : ℕ → E)
    (hx : ∀ j, M.ends (e j) = s(x j, x (j + 1))) (k : ℕ) :
    ∀ j b hb, (walkFrom x e hx k j b hb).edges = (List.range k).map fun i => e (j + i) := by
  induction k with
  | zero =>
    intro j b hb
    subst hb
    rfl
  | succ k ih =>
    intro j b hb
    rw [walkFrom, IndexedWalk.edges_cons, ih, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 1
    omega

private theorem walkFrom_support (x : ℕ → V) (e : ℕ → E)
    (hx : ∀ j, M.ends (e j) = s(x j, x (j + 1))) (k : ℕ) :
    ∀ j b hb, (walkFrom x e hx k j b hb).support = (List.range (k + 1)).map fun i => x (j + i) := by
  induction k with
  | zero =>
    intro j b hb
    subst hb
    rfl
  | succ k ih =>
    intro j b hb
    rw [walkFrom, IndexedWalk.support_cons, ih, List.range_succ_eq_map (n := k + 1), List.map_cons,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 1
    omega

private theorem getD_map_range {α : Type*} (g : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

private theorem CircuitSeq.walk {m : ℕ} {x : ℕ → V} {e : ℕ → E} (hc : CircuitSeq M m x e) :
    ∃ p : M.IndexedWalk (x 0) (x 0), p.IsEulerian ∧ ∀ w : TurningCosts V E,
      p.turningCost w = ∑ j ∈ Finset.range m, w (x (j + 1)) s(e j, e (j + 1)) := by
  have hb : x (0 + m) = x 0 := hc.x_periodic 0
  refine ⟨walkFrom x e hc.ends_eq m 0 (x 0) hb, ⟨?_, ?_⟩, ?_⟩
  · change (walkFrom x e hc.ends_eq m 0 (x 0) hb).edges.Nodup
    rw [walkFrom_edges]
    refine List.Nodup.map_on (fun i hi k hk h => hc.inj i k ?_ ?_ (by simpa using h))
      List.nodup_range
    · simpa using hi
    · simpa using hk
  · intro f
    obtain ⟨j, hj, rfl⟩ := hc.surj f
    rw [walkFrom_edges]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by simp⟩
  · intro w
    rw [IndexedWalk.turningCost_eq_sum w _ (e 0), walkFrom_edges, walkFrom_support,
      List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [getD_map_range _ (m + 1) (j + 1) (x 0) (by omega), getD_map_range _ m j (e 0) hj,
      getD_map_range _ m ((j + 1) % m) (e 0) (Nat.mod_lt _ hc.pos)]
    simp only [Nat.zero_add]
    rw [Function.Periodic.map_mod_nat hc.e_periodic]

end Walks

/-- **From an Eulerian circuit to a Hamiltonian cycle of the line graph.** Let $M$ be an
edge-indexed multigraph with at least one edge, let $w$ be turning costs on $M$, and let $C$ be a
closed indexed walk of $M$ that is Eulerian. Then the line graph of the twice-subdivided multigraph
of $M$ has a Hamiltonian cycle $H$ whose weight for `lineWeight w` equals the turning cost of $C$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 2 and its proof
(Section 4). -/
theorem exists_isHamiltonianCycle_of_isEulerian [DecidableEq V] [DecidableEq E] [Nonempty E]
    (w : TurningCosts V E) {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) :
    ∃ (a : M.HalfEdge ⊕ E) (H : M.subdivideTwice.lineGraph.Walk a a),
      H.IsHamiltonianCycle ∧ M.tourWeight w H = p.turningCost w := by
  obtain ⟨d⟩ := ‹Nonempty E›
  have hne : 0 < p.edges.length := List.length_pos_of_mem (hp.2 d)
  have hc := circuitSeq_of_isEulerian hp d hne
  obtain ⟨H, hH, hsum⟩ := hc.cycleSeq.exists_isHamiltonianCycle
  refine ⟨_, H, hH, ?_⟩
  rw [tourWeight, hsum, hc.sum_lineWeight, turningCost_eq_of_circuit w p d]

/-- **From a Hamiltonian cycle of the line graph to an Eulerian circuit.** Let $M$ be an
edge-indexed multigraph, let $w$ be turning costs on $M$, and let $H$ be a Hamiltonian cycle of the
line graph of the twice-subdivided multigraph of $M$. Then $M$ has a closed indexed walk that is
Eulerian and whose turning cost equals the weight of $H$ for `lineWeight w`.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 2 and its proof
(Section 4). -/
theorem exists_isEulerian_of_isHamiltonianCycle [DecidableEq V] [DecidableEq E]
    (w : TurningCosts V E) {a : M.HalfEdge ⊕ E} {H : M.subdivideTwice.lineGraph.Walk a a}
    (hH : H.IsHamiltonianCycle) :
    ∃ (u : V) (p : M.IndexedWalk u u), p.IsEulerian ∧ p.turningCost w = M.tourWeight w H := by
  obtain ⟨hf, hsum⟩ := cycleSeq_of_isHamiltonianCycle hH
  obtain ⟨m, x, e, hc, hN, t, ht⟩ := hf.exists_circuitSeq
  obtain ⟨p, hp, hcost⟩ := hc.walk
  refine ⟨x 0, p, hp, ?_⟩
  have hper : ∀ i, (fun i => M.lineWeight w
      s(H.getVert (i % H.length), H.getVert ((i + 1) % H.length))) (i + H.length) =
      (fun i => M.lineWeight w s(H.getVert (i % H.length), H.getVert ((i + 1) % H.length))) i := by
    intro i
    simp only [Nat.add_mod_right, show i + H.length + 1 = i + 1 + H.length by omega]
  have h1 : ∑ i ∈ Finset.range (3 * m),
      M.lineWeight w s(liftSeq x e hc.ends_eq i, liftSeq x e hc.ends_eq (i + 1)) =
      ∑ i ∈ Finset.range H.length, (fun i => M.lineWeight w
        s(H.getVert (i % H.length), H.getVert ((i + 1) % H.length))) (t + i) := by
    rw [← hN]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := ht i
    have e2 := ht (i + 1)
    simp only at e1 e2 ⊢
    rw [← e1, ← e2, Nat.add_assoc]
  rw [hcost w, tourWeight, hsum, ← hc.sum_lineWeight w, h1]
  exact sum_range_shift (N := H.length) (φ := fun i => M.lineWeight w
    s(H.getVert (i % H.length), H.getVert ((i + 1) % H.length))) hper t

/-- **Optimal Hamiltonian cycles give optimal Eulerian circuits.** Let $M$ be an edge-indexed
multigraph, let $w$ be turning costs on $M$, and let $H$ be a Hamiltonian cycle of the line graph of
the twice-subdivided multigraph of $M$ whose weight for `lineWeight w` is at most the weight of
every Hamiltonian cycle of that line graph. Then $M$ has an optimal Eulerian circuit whose turning
cost equals the weight of $H$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 2 and its proof
(Section 4). -/
theorem exists_isOptimalEulerianCircuit_of_isHamiltonianCycle [DecidableEq V] [DecidableEq E]
    (w : TurningCosts V E) {a : M.HalfEdge ⊕ E} {H : M.subdivideTwice.lineGraph.Walk a a}
    (hH : H.IsHamiltonianCycle)
    (hmin : ∀ (b : M.HalfEdge ⊕ E) (H' : M.subdivideTwice.lineGraph.Walk b b),
      H'.IsHamiltonianCycle → M.tourWeight w H ≤ M.tourWeight w H') :
    ∃ (u : V) (p : M.IndexedWalk u u),
      M.IsOptimalEulerianCircuit w p ∧ p.turningCost w = M.tourWeight w H := by
  obtain ⟨u, p, hp, hcost⟩ := M.exists_isEulerian_of_isHamiltonianCycle w hH
  refine ⟨u, p, ⟨hp, fun u' q hq => ?_⟩, hcost⟩
  have : Nonempty E := by
    rcases a with h | e
    · exact ⟨h.1.2⟩
    · exact ⟨e⟩
  obtain ⟨b, H', hH', hw⟩ := M.exists_isHamiltonianCycle_of_isEulerian w hq
  rw [hcost, ← hw]
  exact hmin b H' hH'

section Transitions

variable {M}

private theorem turns_eq_of_closed {u : V} (p : M.IndexedWalk u u) (d : E) :
    p.turns = (List.range p.edges.length).map fun j =>
      (p.support.getD ((j + 1) % p.edges.length) u,
        s(p.edges.getD (j % p.edges.length) d, p.edges.getD ((j + 1) % p.edges.length) d)) := by
  rw [IndexedWalk.turns_eq p d]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [Nat.mod_eq_of_lt hj]
  rcases Nat.lt_or_ge (j + 1) p.edges.length with h | h
  · rw [Nat.mod_eq_of_lt h]
  · rw [show j + 1 = p.edges.length by omega, Nat.mod_self, IndexedWalk.support_getD_length,
      IndexedWalk.support_getD_zero]

private theorem mem_transitionSystem_iff [DecidableEq V] [DecidableEq E] {u : V}
    (p : M.IndexedWalk u u) (d : E) (v : V) (s : Sym2 E) :
    s ∈ p.transitionSystem v ↔ ∃ j < p.edges.length,
      p.support.getD ((j + 1) % p.edges.length) u = v ∧
        s(p.edges.getD (j % p.edges.length) d, p.edges.getD ((j + 1) % p.edges.length) d) = s := by
  simp only [IndexedWalk.transitionSystem, List.mem_toFinset, List.mem_map, List.mem_filter,
    turns_eq_of_closed p d, List.mem_range, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨j, hj, hab⟩, rfl⟩, rfl⟩
    simp only [Prod.mk.injEq] at hab
    exact ⟨j, hj, hab.1, hab.2⟩
  · rintro ⟨j, hj, hv, hs⟩
    exact ⟨v, s, ⟨⟨j, hj, by rw [hv, hs]⟩, rfl⟩, rfl⟩

/-- **An Eulerian circuit determines a transition system at every vertex.** Let $M$ be an
edge-indexed multigraph and let $C$ be a closed indexed walk of $M$ that is Eulerian. For every
vertex $v$, the turn pairs of $C$ at $v$ form a transition system at $v$: each of them is a pairing
at $v$, and every edge incident with $v$ belongs to exactly one of them.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
theorem isTransitionSystem_transitionSystem [DecidableEq V] [DecidableEq E] {u : V}
    {p : M.IndexedWalk u u} (hp : p.IsEulerian) (v : V) :
    M.IsTransitionSystem v (p.transitionSystem v) := by
  rcases Nat.eq_zero_or_pos p.edges.length with h0 | hne
  · have hE : IsEmpty E := ⟨fun f => by
      have := hp.2 f
      rw [List.length_eq_zero_iff.mp h0] at this
      simp at this⟩
    refine ⟨fun s hs => ?_, fun f _ => isEmptyElim f⟩
    simp [IndexedWalk.transitionSystem, IndexedWalk.turns, List.length_eq_zero_iff.mp h0] at hs
  obtain ⟨d⟩ : Nonempty E := ⟨p.edges.get ⟨0, hne⟩⟩
  have hc := circuitSeq_of_isEulerian hp d hne
  set m := p.edges.length with hm
  set x : ℕ → V := fun j => p.support.getD (j % m) u with hx
  set e : ℕ → E := fun j => p.edges.getD (j % m) d with he
  have hmem : ∀ s, s ∈ p.transitionSystem v ↔ ∃ j < m, x (j + 1) = v ∧ s(e j, e (j + 1)) = s := by
    intro s
    rw [mem_transitionSystem_iff p d v s]
  refine ⟨fun s hs => ?_, fun f hf => ?_⟩
  · obtain ⟨j, -, hv, rfl⟩ := (hmem s).mp hs
    refine ⟨e j, e (j + 1), rfl, hc.e_ne_succ j, ?_, ?_⟩
    · rw [M.inc_iff, hc.ends_eq, ← hv]
      exact Sym2.mem_mk_right _ _
    · rw [M.inc_iff, hc.ends_eq, ← hv]
      exact Sym2.mem_mk_left _ _
  · obtain ⟨j₀, hj₀, rfl⟩ := hc.surj f
    have hv := (M.inc_iff v (e j₀)).mp hf
    rw [hc.ends_eq, Sym2.mem_iff] at hv
    have hlt : ∀ j, j % m < m := fun j => Nat.mod_lt _ hc.pos
    rcases hv with hv | hv
    · -- `v` is the first endpoint of `e j₀`: the turn before `e j₀`.
      set j' := (j₀ + m - 1) % m with hj'
      have hj'1 : (j' + 1) % m = j₀ % m := by
        rw [hj', Nat.mod_add_mod, show j₀ + m - 1 + 1 = j₀ + m by omega, Nat.add_mod_right]
      have hxj : x (j' + 1) = x j₀ := by
        rw [← Function.Periodic.map_mod_nat hc.x_periodic (j' + 1), hj'1,
          Function.Periodic.map_mod_nat hc.x_periodic]
      have hej : e (j' + 1) = e j₀ := by
        rw [← Function.Periodic.map_mod_nat hc.e_periodic (j' + 1), hj'1,
          Function.Periodic.map_mod_nat hc.e_periodic]
      refine ⟨s(e j', e (j' + 1)), ⟨(hmem _).mpr ⟨j', hlt _, by rw [hxj, hv], rfl⟩, ?_⟩, ?_⟩
      · rw [hej]
        exact Sym2.mem_mk_right _ _
      · rintro s ⟨hs, hfs⟩
        obtain ⟨j, hj, hjv, rfl⟩ := (hmem s).mp hs
        rcases Sym2.mem_iff.mp hfs with h | h
        · exfalso
          rw [hc.e_eq_iff, Nat.mod_eq_of_lt hj₀, Nat.mod_eq_of_lt hj] at h
          subst h
          exact hc.x_ne_succ j₀ (hv.symm.trans hjv.symm)
        · have h2 : (j + 1) % m = (j' + 1) % m := by
            rw [hj'1, ← (hc.e_eq_iff _ _).mp h.symm]
          have h3 := Nat.ModEq.add_right_cancel' 1 h2
          unfold Nat.ModEq at h3
          rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (hlt _)] at h3
          rw [h3]
    · -- `v` is the second endpoint of `e j₀`: the turn after `e j₀`.
      refine ⟨s(e j₀, e (j₀ + 1)), ⟨(hmem _).mpr ⟨j₀, hj₀, hv.symm, rfl⟩, ?_⟩, ?_⟩
      · exact Sym2.mem_mk_left _ _
      · rintro s ⟨hs, hfs⟩
        obtain ⟨j, hj, hjv, rfl⟩ := (hmem s).mp hs
        rcases Sym2.mem_iff.mp hfs with h | h
        · rw [hc.e_eq_iff, Nat.mod_eq_of_lt hj₀, Nat.mod_eq_of_lt hj] at h
          rw [h]
        · exfalso
          have hxj : x (j + 1) = x j₀ := by
            rw [← Function.Periodic.map_mod_nat hc.x_periodic (j + 1), (hc.e_eq_iff _ _).mp h.symm,
              Function.Periodic.map_mod_nat hc.x_periodic]
          exact hc.x_ne_succ j₀ ((hxj.symm.trans hjv).trans hv)

private theorem CircuitSeq.turn_inj {m : ℕ} {x : ℕ → V} {e : ℕ → E} (hc : CircuitSeq M m x e)
    {i j : ℕ} (hi : i < m) (hj : j < m) (hv : x (i + 1) = x (j + 1))
    (hs : s(e i, e (i + 1)) = s(e j, e (j + 1))) : i = j := by
  have h2 := hc.two_le
  rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, h2'⟩
  · have := (hc.e_eq_iff i j).mp h1
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · exfalso
    have a1 := (hc.e_eq_iff i (j + 1)).mp h1
    have a2 := (hc.e_eq_iff (i + 1) j).mp h2'
    rw [Nat.mod_eq_of_lt hi] at a1
    rw [Nat.mod_eq_of_lt hj] at a2
    have a3 : (i + 2) % m = i % m := by
      rw [Nat.mod_eq_of_lt hi, show i + 2 = i + 1 + 1 by omega, ← Nat.mod_add_mod, a2, ← a1]
    have a4 := Nat.sub_mod_eq_zero_of_mod_eq a3
    rw [show i + 2 - i = 2 by omega] at a4
    have hm2 : m = 2 := by
      have := Nat.le_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero a4)
      omega
    subst hm2
    have hx2 : x 2 = x 0 := by simpa using hc.x_periodic 0
    have h01 := hc.x_ne_succ 0
    have hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01 (by simpa [hx2] using hv.symm)
    · exact h01 (by simpa [hx2] using hv)

private theorem nodup_turns {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) :
    p.turns.Nodup := by
  rcases Nat.eq_zero_or_pos p.edges.length with h0 | hne
  · simp [IndexedWalk.turns, List.length_eq_zero_iff.mp h0]
  obtain ⟨d⟩ : Nonempty E := ⟨p.edges.get ⟨0, hne⟩⟩
  have hc := circuitSeq_of_isEulerian hp d hne
  rw [turns_eq_of_closed p d]
  refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
  rw [List.mem_range] at hi hj
  simp only [Prod.mk.injEq] at hij
  exact hc.turn_inj hi hj hij.1 hij.2

/-- **Turning cost as a sum over transition systems.** Let $M$ be an edge-indexed multigraph with
finitely many vertices, let $w$ be turning costs on $M$, and let $C$ be a closed indexed walk of $M$
that is Eulerian. Then the turning cost of $C$ is $\sum_v \sum_{\{e, f\} \in T_C(v)} w_v(e, f)$,
where $T_C(v)$ is the set of turn pairs of $C$ at $v$.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2. -/
theorem turningCost_eq_sum_transitionSystem [Fintype V] [DecidableEq V] [DecidableEq E]
    (w : TurningCosts V E) {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) :
    p.turningCost w = ∑ v, ∑ s ∈ p.transitionSystem v, w v s := by
  have hnd := nodup_turns hp
  rw [IndexedWalk.turningCost, ← List.sum_toFinset _ hnd,
    ← Finset.sum_fiberwise p.turns.toFinset Prod.fst (fun t => w t.1 t.2)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hT : p.transitionSystem v =
      (p.turns.toFinset.filter (fun t => t.1 = v)).image Prod.snd := by
    ext s
    simp [IndexedWalk.transitionSystem]
  rw [hT, Finset.sum_image]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  · intro t ht t' ht' h
    exact Prod.ext ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm) h

/-- **An Eulerian circuit has zero cost exactly when all its transitions are free.**
An Eulerian circuit on finitely many vertices has zero turning cost exactly when each of its
transition pairs has zero cost, since every summand in the turning cost is nonnegative.

Source: derived here. -/
theorem turningCost_eq_zero_iff_transitionSystem [Finite V] [DecidableEq V] [DecidableEq E]
    (w : TurningCosts V E) {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) :
    p.turningCost w = 0 ↔ ∀ v, ∀ s ∈ p.transitionSystem v, w v s = 0 := by
  let _ := Fintype.ofFinite V
  rw [turningCost_eq_sum_transitionSystem w hp]
  constructor
  · intro h v s hs
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp h v (Finset.mem_univ v)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp hv s hs
  · intro h
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero (h v)

/-- **An Eulerian circuit has a constant edge label when every turn preserves it.**
If an edge label is preserved at every transition of an Eulerian circuit, it is constant on
all edges. In particular, no proper nonempty subset of edges can be closed under its transitions.
The label formulation is derived here; the source uses the fact that the Eulerian circuit of the
replacement graph cannot have more than one component.

Source: [Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with
turning costs* (§5.2, proof of Theorem 4, p. 11)][ellisMonaghan2013turningCosts]. -/
theorem edgeLabel_eq_of_transitionSystem [DecidableEq V] [DecidableEq E] {α : Type*}
    {u : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) (label : E → α)
    (h : ∀ (v : V) (e f : E), s(e, f) ∈ p.transitionSystem v → label e = label f)
    (e f : E) : label e = label f := by
  have hs (j : ℕ) (hj : j + 1 < p.edges.length) :
      label (p.edges.getD j e) = label (p.edges.getD (j + 1) e) := by
    apply h (p.support.getD ((j + 1) % p.edges.length) u)
    refine (mem_transitionSystem_iff p e _ _).mpr ⟨j, by omega, rfl, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : j < p.edges.length), Nat.mod_eq_of_lt hj]
  have hconst (j : ℕ) (hj : j < p.edges.length) :
      label (p.edges.getD j e) = label (p.edges.getD 0 e) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hs j hj).symm.trans (ih (by omega))
  have hlabel (a : E) : label a = label (p.edges.getD 0 e) := by
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp (hp.2 a)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hja] using hconst j hj
  exact (hlabel e).trans (hlabel f).symm

/-- **A closed parallel pair obstructs an Eulerian circuit using other edges.**
If two parallel edges are paired at both ends and another edge exists, their turns would form
an isolated two-edge circuit. They cannot both occur as such a pair in an Eulerian circuit.
This two-edge criterion is derived here; the source rules out a disconnected circuit in its
argument for the variable replacement.

Source: [Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with
turning costs* (§5.2, proof of Theorem 4, p. 11)][ellisMonaghan2013turningCosts]. -/
theorem false_of_closed_parallelPair [DecidableEq V] [DecidableEq E]
    {u x y : V} {p : M.IndexedWalk u u} (hp : p.IsEulerian) {e f g : E}
    (he : M.ends e = s(x, y)) (hf : M.ends f = s(x, y)) (hge : g ≠ e) (hgf : g ≠ f)
    (hx : s(e, f) ∈ p.transitionSystem x) (hy : s(e, f) ∈ p.transitionSystem y) : False := by
  have guard (v : V) (a b : E) (ht : s(a, b) ∈ p.transitionSystem v) (ha : a = e ∨ a = f) :
      b = e ∨ b = f := by
    have hT := isTransitionSystem_transitionSystem hp v
    have haInc : M.Inc v a := by
      obtain ⟨c, d, hcd, -, hc, hd⟩ := hT.1 _ ht
      rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · exact hd
    have haEnds : M.ends a = s(x, y) := ha.elim (fun h => h ▸ he) (fun h => h ▸ hf)
    have hv := (M.inc_iff v a).mp haInc
    rw [haEnds, Sym2.mem_iff] at hv
    have hpair : s(e, f) ∈ p.transitionSystem v := hv.elim (fun h => h ▸ hx) (fun h => h ▸ hy)
    obtain ⟨t, -, huniq⟩ := hT.2 a haInc
    have hsame := (huniq _ ⟨ht, Sym2.mem_mk_left _ _⟩).trans
      (huniq _ ⟨hpair, Sym2.mem_iff.mpr ha⟩).symm
    exact Sym2.mem_iff.mp (hsame ▸ Sym2.mem_mk_right a b)
  have hpreserve (v : V) (a b : E) (ht : s(a, b) ∈ p.transitionSystem v) :
      (a = e ∨ a = f) = (b = e ∨ b = f) := by
    refine propext ⟨guard v a b ht, guard v b a ?_⟩
    rwa [Sym2.eq_swap]
  have hlabel := edgeLabel_eq_of_transitionSystem hp (fun a => a = e ∨ a = f) hpreserve e g
  exact (Eq.mp hlabel (Or.inl rfl)).elim hge hgf

/-- **Each incident edge has a mate in an Eulerian transition system.**
A transition system induces an involution on the incident edges by taking each edge to its
unique mate at the vertex. The mate is a different edge and the matched pair belongs to the
transition system.

Source: derived here. -/
theorem exists_transitionMate {v : V} {T : Finset (Sym2 E)}
    (hT : M.IsTransitionSystem v T) :
    ∃ mate : {e // M.Inc v e} → {e // M.Inc v e}, Function.Involutive mate ∧
      ∀ e, mate e ≠ e ∧ s(e.val, (mate e).val) ∈ T := by
  classical
  have hex (e : {e // M.Inc v e}) :
      ∃! f : {e // M.Inc v e}, f ≠ e ∧ s(e.val, f.val) ∈ T := by
    obtain ⟨t, ⟨ht, he⟩, huniq⟩ := hT.2 e.val e.prop
    obtain ⟨a, b, rfl, hab, ha, hb⟩ := hT.1 t ht
    have hmate : ∃ f : {e // M.Inc v e}, f ≠ e ∧ s(e.val, f.val) ∈ T := by
      rcases Sym2.mem_iff.mp he with h | h
      · refine ⟨⟨b, hb⟩, ?_, ?_⟩
        · intro hbe
          exact hab ((congrArg Subtype.val hbe).trans h).symm
        · rwa [h]
      · refine ⟨⟨a, ha⟩, ?_, ?_⟩
        · intro hae
          exact hab ((congrArg Subtype.val hae).trans h)
        · rwa [h, Sym2.eq_swap]
    obtain ⟨f, hf⟩ := hmate
    refine ⟨f, hf, fun g hg => ?_⟩
    have hfg := (huniq _ ⟨hg.2, Sym2.mem_mk_left _ _⟩).trans
      (huniq _ ⟨hf.2, Sym2.mem_mk_left _ _⟩).symm
    rcases Sym2.eq_iff.mp hfg with ⟨-, h⟩ | ⟨-, h⟩
    · exact Subtype.ext h
    · exact (hg.1 (Subtype.ext h)).elim
  let mate := fun e => Classical.choose (hex e)
  have hmate (e : {e // M.Inc v e}) := Classical.choose_spec (hex e)
  refine ⟨mate, ?_, fun e => (hmate e).1⟩
  intro e
  apply ((hmate (mate e)).2 e ?_).symm
  refine ⟨(hmate e).1.1.symm, ?_⟩
  rw [Sym2.eq_swap]
  exact (hmate e).1.2

end Transitions

/-- **The twice-subdivided multigraph has no parallel edges.** For every edge-indexed multigraph,
distinct edges of its twice-subdivided multigraph have distinct endpoint pairs.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2
(Section 4). -/
theorem subdivideTwice_ends_injective [DecidableEq V] :
    Function.Injective M.subdivideTwice.ends := by
  intro y y' hyy'
  have hinc : ∀ z, M.subdivideTwice.Inc z y ↔ M.subdivideTwice.Inc z y' := fun z => by
    simp only [Inc, hyy']
  rcases y with h | e <;> rcases y' with h' | e'
  · have := (hinc (.inr h)).mp ((M.subdivideTwice_inc_inl _ _).mpr (Or.inr rfl))
    rw [subdivideTwice_inc_inl] at this
    rcases this with h1 | h1
    · exact absurd h1 Sum.inr_ne_inl
    · rw [Sum.inr.injEq] at h1
      rw [h1]
  · have := (hinc (.inl h.1.1)).mp ((M.subdivideTwice_inc_inl _ _).mpr (Or.inl rfl))
    rw [subdivideTwice_inc_inr] at this
    obtain ⟨_, _, h1⟩ := this
    exact absurd h1 Sum.inl_ne_inr
  · have := (hinc (.inl h'.1.1)).mpr ((M.subdivideTwice_inc_inl _ _).mpr (Or.inl rfl))
    rw [subdivideTwice_inc_inr] at this
    obtain ⟨_, _, h1⟩ := this
    exact absurd h1 Sum.inl_ne_inr
  · obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (M.ends e)
    have ha : M.Inc a e := (M.inc_iff a e).mpr (by rw [← hab]; exact Sym2.mem_mk_left a b)
    have := (hinc (.inr ⟨(a, e), ha⟩)).mp ((M.subdivideTwice_inc_inr _ _).mpr ⟨_, rfl, rfl⟩)
    rw [subdivideTwice_inc_inr] at this
    obtain ⟨h1, he1, hy⟩ := this
    rw [Sum.inr.injEq] at hy
    rw [← he1, ← hy]

end EdgeIndexedMultigraph
end SimpleGraph
