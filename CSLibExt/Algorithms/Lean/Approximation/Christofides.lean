/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MetricTSPMatching
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Christofides' 3/2-approximation for metric TSP

Christofides' algorithm on the complete graph on a list `V` of distinct vertices, with a cost
function `d`: compute a minimum spanning tree `T`, a minimum-weight perfect matching `M` on the
vertices of odd degree in `T`, an Euler circuit of the multigraph `T ⊎ M`, and shortcut repeated
vertices.

The algorithm chooses the tree, the matching and the circuit, so a run of it,
`ChristofidesRun d V`, records each choice together with the condition it must meet, and the
results hold for every run. As for `APPROX-TSP-TOUR` (`approxTSPTour`), the minimum spanning tree
is rooted: a root with the `Forest` of its subtrees, of minimum weight among all rooted spanning
trees of `V` (`IsMinSpanning`). The tree and the matching become edge-indexed multigraphs on the
vertex type (`treeMultigraph`, `PerfectMatchingOn.toMultigraph`), and `T ⊎ M` is their disjoint
sum (`christofidesMultigraph`), so a pair that is both an edge of `T` and a pair of `M` gives two
parallel edges. The circuit starts at a vertex of `V`, and the returned tour
`ChristofidesRun.tour` keeps the first visit of each vertex of the circuit.

## Main results

* `even_card_oddDegreeVertices`: a rooted tree has an even number of vertices of odd degree
  (the handshake lemma), so perfect matchings on them exist.
* `ChristofidesRun.isTour_tour`: every run returns a tour of `V`, whatever the costs.
* `ChristofidesRun.three_halves_approx`: for a symmetric cost with the triangle inequality, every
  run returns a tour of `V`, and twice its cost is at most three times the cost of every tour of
  `V`.

The proof follows the usual analysis: the circuit costs `d(T) + d(M)` and shortcutting does not
increase the cost; `d(T)` is at most the cost of any tour, since a tour minus its closing edge is
a spanning path; and `2 d(M)` is at most the cost of any tour
(`two_nsmul_weight_le_tourCost_of_subset`). On a single vertex `v` the circuit is empty and the
tour is `(v)`, of cost `d(v, v)`, which may be positive; there the bound is checked directly.

## References

* [N. Christofides, *Worst-Case Analysis of a New Heuristic for the Travelling Salesman
  Problem* (§2, Theorem 1 and Lemma 1, pp. 2–4)][christofides2022worstcase]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (§2.4,
  Theorem 2.13, pp. 45–47)][williamson2011design]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MetricTSP

open SimpleGraph (EdgeIndexedMultigraph)

/-! ### Rooted trees as multigraphs -/

theorem IsMinSpanning.nodup {α : Type*} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {d : α → α → R} {V : List α} {r : α} {F : Forest α} (h : IsMinSpanning d V r F) :
    (r :: F.preorder).Nodup :=
  h.1.2.nodup_iff.2 h.1.1

/-- **Edges of a rooted tree.** For a vertex $p$ and a forest $F$ in left-child right-sibling
form, the list of the edges of $F$ below $p$, as unordered pairs of vertices, is defined by
recursion on $F$: the empty forest has no edges, and the forest with first root $v$, children
forest $C$ and sibling forest $S$ has the edge $\{p, v\}$, followed by the edges of $C$ below $v$,
followed by the edges of $S$ below $p$. -/
def Forest.edges {α : Type*} (p : α) : Forest α → List (Sym2 α)
  | .nil => []
  | .cons v ch sib => s(p, v) :: (ch.edges v ++ sib.edges p)

namespace Forest

variable {α : Type*}

theorem mem_of_mem_edges {p : α} {F : Forest α} {e : Sym2 α} (he : e ∈ F.edges p) {x : α}
    (hx : x ∈ e) : x ∈ p :: F.preorder := by
  induction F generalizing p with
  | nil => simp [edges] at he
  | cons v ch sib ihc ihs =>
    simp only [edges, List.mem_cons, List.mem_append] at he
    simp only [preorder, List.cons_append, List.mem_cons, List.mem_append]
    rcases he with rfl | he | he
    · rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have := ihc he
      simp only [List.mem_cons] at this
      tauto
    · have := ihs he
      simp only [List.mem_cons] at this
      tauto

theorem exists_mem_edges_of_mem {p : α} {F : Forest α} (hF : F ≠ .nil) {x : α}
    (hx : x ∈ p :: F.preorder) : ∃ e ∈ F.edges p, x ∈ e := by
  induction F generalizing p with
  | nil => exact absurd rfl hF
  | cons v ch sib ihc ihs =>
    simp only [preorder, List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | hx
    · exact ⟨s(x, v), by simp [edges], Sym2.mem_mk_left x v⟩
    · exact ⟨s(p, x), by simp [edges], Sym2.mem_mk_right p x⟩
    · have hch : ch ≠ .nil := by
        rintro rfl
        simp [preorder] at hx
      obtain ⟨e, he, hxe⟩ := ihc (p := v) hch (List.mem_cons_of_mem v hx)
      exact ⟨e, by simp [edges, he], hxe⟩
    · have hsib : sib ≠ .nil := by
        rintro rfl
        simp [preorder] at hx
      obtain ⟨e, he, hxe⟩ := ihs (p := p) hsib (List.mem_cons_of_mem p hx)
      exact ⟨e, by simp [edges, he], hxe⟩

theorem not_isDiag_of_mem_edges {p : α} {F : Forest α} (h : (p :: F.preorder).Nodup)
    {e : Sym2 α} (he : e ∈ F.edges p) : ¬e.IsDiag := by
  induction F generalizing p with
  | nil => simp [edges] at he
  | cons v ch sib ihc ihs =>
    simp only [edges, List.mem_cons, List.mem_append] at he
    simp only [preorder] at h
    rcases he with rfl | he | he
    · rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact (List.nodup_cons.1 h).1 (by simp)
    · exact ihc (p := v) (h.sublist ((List.sublist_append_left _ _).cons p)) he
    · exact ihs (p := p) (h.sublist ((List.sublist_append_right _ _).cons_cons p)) he

theorem get_edges_ne_diag {p : α} {F : Forest α} (h : (p :: F.preorder).Nodup)
    (i : Fin (F.edges p).length) (x : α) : (F.edges p).get i ≠ s(x, x) := fun hi =>
  not_isDiag_of_mem_edges h (List.get_mem _ i) (hi ▸ Sym2.mk_isDiag_iff.2 rfl)

theorem sum_map_edges {R : Type*} [AddCommMonoid R] (d : α → α → R) (hd : ∀ x y, d x y = d y x)
    (p : α) (F : Forest α) : ((F.edges p).map (Sym2.lift ⟨d, hd⟩)).sum = F.weight d p := by
  induction F generalizing p with
  | nil => rfl
  | cons v ch sib ihc ihs =>
    simp only [edges, weight, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      Sym2.lift_mk, ihc, ihs, add_assoc]

end Forest

/-- **A rooted tree as an edge-indexed multigraph.** Let $r$ be a vertex and $F$ a forest such
that $r$ followed by the vertices of $F$ in preorder has no repeated entries, and let
$e_0, \dots, e_{m-1}$ be the edges of $F$ below $r$. The tree with root $r$ and subtree forest $F$
is the edge-indexed multigraph with vertex type $\alpha$ and edges $0, \dots, m - 1$, the edge $i$
having endpoints $e_i$. -/
def treeMultigraph {α : Type*} (r : α) (F : Forest α) (h : (r :: F.preorder).Nodup) :
    EdgeIndexedMultigraph α (Fin (F.edges r).length) where
  ends i := (F.edges r).get i
  loopless := Forest.get_edges_ne_diag h

/-- **Vertices of odd degree in a rooted tree.** Let $r$ be a vertex and $F$ a forest such that
$r$ followed by the vertices of $F$ in preorder has no repeated entries, and let $T$ be the tree
with root $r$ and subtree forest $F$ as an edge-indexed multigraph. Its set of vertices of odd
degree is the finite set of the vertices $v$, among $r$ and the vertices of $F$, whose degree
$\deg_T(v)$, the number of edges of $T$ with endpoint $v$, is odd.

Sources:
- [N. Christofides, *Worst-Case Analysis of a New Heuristic for the Travelling Salesman
  Problem* (§2, p. 2: the set of the vertices of odd degree in the tree)][christofides2022worstcase]
- [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (§2.4, p. 46:
  the set $O$ of the odd-degree nodes of the tree)][williamson2011design] -/
noncomputable def oddDegreeVertices {α : Type*} [DecidableEq α] (r : α) (F : Forest α)
    (h : (r :: F.preorder).Nodup) : Finset α :=
  (r :: F.preorder).toFinset.filter fun v => Odd ((treeMultigraph r F h).degree v)

/-- Two vertices of a finite set, the endpoints of a pair that is not a loop. -/
private theorem card_filter_mem_sym2 {α : Type*} [DecidableEq α] {S : Finset α} {e : Sym2 α}
    (he : ¬e.IsDiag) (hS : ∀ x ∈ e, x ∈ S) : (S.filter fun v => v ∈ e).card = 2 := by
  induction e using Sym2.ind with
  | h x y =>
    rw [Sym2.mk_isDiag_iff] at he
    rw [show (S.filter fun v => v ∈ s(x, y)) = {x, y} from ?_, Finset.card_pair he]
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => Sym2.mem_iff.1 h.2, fun h => ⟨hS v (Sym2.mem_iff.2 h), Sym2.mem_iff.2 h⟩⟩

/-- **A rooted tree has an even number of vertices of odd degree.** Let $r$ be a vertex and $F$ a
forest such that $r$ followed by the vertices of $F$ in preorder has no repeated entries, and let
$T$ be the tree with root $r$ and subtree forest $F$ as an edge-indexed multigraph. Then its set
of vertices of odd degree has an even number of elements.

Sources:
- [N. Christofides, *Worst-Case Analysis of a New Heuristic for the Travelling Salesman
  Problem* (§2, p. 2: this set always has an even number of elements)][christofides2022worstcase]
- [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (§2.4, p. 46:
  the parity argument from the sum of the degrees)][williamson2011design] -/
theorem even_card_oddDegreeVertices {α : Type*} [DecidableEq α] (r : α) (F : Forest α)
    (h : (r :: F.preorder).Nodup) : Even (oddDegreeVertices r F h).card := by
  set S := (r :: F.preorder).toFinset
  have hpair : ∀ i : Fin (F.edges r).length,
      (S.filter fun v => v ∈ (F.edges r).get i).card = 2 := fun i =>
    card_filter_mem_sym2 (Forest.not_isDiag_of_mem_edges h (List.get_mem _ i))
      fun x hx => List.mem_toFinset.2 (Forest.mem_of_mem_edges (List.get_mem _ i) hx)
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S)
    (t := (Finset.univ : Finset (Fin (F.edges r).length)))
    (r := fun v i => v ∈ (F.edges r).get i)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, hpair, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcount
  have hsum : ∑ v ∈ S, (treeMultigraph r F h).degree v = (F.edges r).length * 2 := by
    rw [← hcount]
    exact Finset.sum_congr rfl fun v _ =>
      (@EdgeIndexedMultigraph.filter_inc_card α _ (treeMultigraph r F h) _ v
        fun i => Sym2.Mem.decidable v ((F.edges r).get i)).symm
  have heven : Even (∑ v ∈ S, (treeMultigraph r F h).degree v) :=
    ⟨(F.edges r).length, by omega⟩
  exact (Finset.even_sum_iff_even_card_odd _).1 heven

/-! ### Perfect matchings as multigraphs -/

theorem PerfectMatchingOn.pair_ne_diag {α : Type*} [DecidableEq α] {O : Finset α}
    (M : PerfectMatchingOn O) (a : M.firsts) (x : α) :
    s((a : α), (M.pairing a : α)) ≠ s(x, x) := by
  intro h
  have hdiag : s((a : α), (M.pairing a : α)).IsDiag := h ▸ Sym2.mk_isDiag_iff.2 rfl
  exact (Finset.mem_sdiff.1 (M.pairing a).2).2 (Sym2.mk_isDiag_iff.1 hdiag ▸ a.2)

/-- **A perfect matching as an edge-indexed multigraph.** Let $M$ be a perfect matching on a
finite set $O$ of vertices, with set of first entries $A \subseteq O$ and bijection
$\mu \colon A \to O \setminus A$. Its multigraph is the edge-indexed multigraph with vertex type
$\alpha$ and edge set $A$, the edge $a \in A$ having endpoints $\{a, \mu(a)\}$. -/
def PerfectMatchingOn.toMultigraph {α : Type*} [DecidableEq α] {O : Finset α}
    (M : PerfectMatchingOn O) : EdgeIndexedMultigraph α M.firsts where
  ends a := s((a : α), (M.pairing a : α))
  loopless := M.pair_ne_diag

/-- **The multigraph $T \uplus M$.** Let $r$ be a vertex and $F$ a forest such that $r$ followed
by the vertices of $F$ in preorder has no repeated entries, let $T$ be the tree with root $r$ and
subtree forest $F$ as an edge-indexed multigraph, and let $M$ be a perfect matching on the set of
the vertices of odd degree in $T$, with set of first entries $A$ and bijection $\mu$. The
multigraph $T \uplus M$ is the disjoint sum of $T$ and the multigraph of $M$: its vertex type is
$\alpha$, its edges are the edges of $T$ and the elements of $A$, kept apart, and each edge keeps
its endpoints, those it has in $T$ for an edge of $T$, and $\{a, \mu(a)\}$ for $a \in A$.

Sources:
- [N. Christofides, *Worst-Case Analysis of a New Heuristic for the Travelling Salesman
  Problem* (proof of Theorem 1, p. 3: the graph on the links of the tree and of the
  matching)][christofides2022worstcase]
- [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (§2.4, p. 46:
  the matching edges added to the tree)][williamson2011design] -/
noncomputable def christofidesMultigraph {α : Type*} [DecidableEq α] (r : α) (F : Forest α)
    (h : (r :: F.preorder).Nodup) (M : PerfectMatchingOn (oddDegreeVertices r F h)) :
    EdgeIndexedMultigraph α (Fin (F.edges r).length ⊕ M.firsts) :=
  (treeMultigraph r F h).disjointSum M.toMultigraph

/-! ### Christofides' algorithm -/

/-- **Christofides' algorithm.** Let $d$ be a cost function on the vertices with values in an
additive commutative monoid with a linear order, and let $V$ be a list of vertices; the algorithm
runs on the complete graph on $V$ with costs $d$. A run of Christofides' algorithm on $V$ with
costs $d$ consists of

* a minimum spanning tree $T$ of $V$ for $d$, given by its root $r$ and the forest $F$ of the
  subtrees of $r$: the entries of $V$ are distinct, $r$ followed by the vertices of $F$ in
  preorder is a permutation of $V$, and the weight of this tree, the total cost $d(x, c)$ of its
  edges from a vertex $x$ to a child $c$ of $x$, is at most the weight of every rooted spanning
  tree of $V$;
* a perfect matching $M$ on the set $O$ of the vertices of odd degree in $T$, of minimum weight:
  $d(M) \le d(M')$ for every perfect matching $M'$ on $O$, where a perfect matching with set of
  first entries $A \subseteq O$ and bijection $\mu \colon A \to O \setminus A$ has weight
  $d(M) = \sum_{a \in A} d(a, \mu(a))$;
* an Euler circuit of the multigraph $T \uplus M$ at a vertex $u$ of $V$: a closed indexed walk
  from $u$ to $u$ in $T \uplus M$ that traverses every edge of $T \uplus M$ exactly once.

The run returns a tour by shortcutting the repeated vertices of the circuit. The algorithm leaves
open which minimum spanning tree, which minimum-weight matching and which Euler circuit it takes;
a run records one choice of each.

Sources:
- [N. Christofides, *Worst-Case Analysis of a New Heuristic for the Travelling Salesman
  Problem* (§2 and the proof of Theorem 1, pp. 2–4)][christofides2022worstcase]
- [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (§2.4, p. 46:
  Christofides' algorithm)][williamson2011design] -/
structure ChristofidesRun {α : Type*} {R : Type*} [DecidableEq α] [AddCommMonoid R]
    [LinearOrder R] (d : α → α → R) (V : List α) where
  /-- The root `r` of the minimum spanning tree `T`. -/
  root : α
  /-- The forest of the subtrees of the root of `T`. -/
  forest : Forest α
  /-- `T` is a minimum spanning tree of `V` for `d`. -/
  isMinSpanning : IsMinSpanning d V root forest
  /-- A perfect matching `M` on the vertices of odd degree in `T`. -/
  matching : PerfectMatchingOn (oddDegreeVertices root forest isMinSpanning.nodup)
  /-- `M` has minimum weight among the perfect matchings on the vertices of odd degree in `T`. -/
  matching_le : ∀ M' : PerfectMatchingOn (oddDegreeVertices root forest isMinSpanning.nodup),
    matching.weight d ≤ M'.weight d
  /-- The vertex at which the Euler circuit starts and ends. -/
  start : α
  /-- The circuit starts at a vertex of `V`. -/
  start_mem : start ∈ V
  /-- A closed indexed walk in the multigraph `T ⊎ M`. -/
  circuit :
    (christofidesMultigraph root forest isMinSpanning.nodup matching).IndexedWalk start start
  /-- The circuit traverses every edge of `T ⊎ M` exactly once. -/
  isEulerian : circuit.IsEulerian

/-- **The tour returned by Christofides' algorithm.** For a run of Christofides' algorithm whose
Euler circuit visits the vertices $w_0, w_1, \dots, w_k = w_0$ in this order, the returned tour
shortcuts repeated vertices: it is the list $w_0, w_1, \dots, w_k$ with every entry that repeats
an earlier entry deleted, so that each vertex is kept at its first occurrence only.

Sources:
- [N. Christofides, *Worst-Case Analysis of a New Heuristic for the Travelling Salesman
  Problem* (proof of Theorem 1, pp. 3–4: paths of the circuit replaced by single
  links)][christofides2022worstcase]
- [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (§2.4, pp. 45–46:
  shortcutting, which keeps the first occurrence of each city)][williamson2011design] -/
noncomputable def ChristofidesRun.tour {α : Type*} {R : Type*} [DecidableEq α] [AddCommMonoid R]
    [LinearOrder R] {d : α → α → R} {V : List α} (run : ChristofidesRun d V) : List α :=
  run.circuit.support.eraseDups

/-! ### The 3/2 bound -/

section Walk

variable {α E : Type*} {M : EdgeIndexedMultigraph α E}

private theorem support_eq_cons_tail {u w : α} (p : M.IndexedWalk u w) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private theorem exists_support_eq_append {u w : α} (p : M.IndexedWalk u w) :
    ∃ L, p.support = L ++ [w] := by
  induction p with
  | nil v => exact ⟨[], rfl⟩
  | @cons u v w e he p ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨u :: L, by rw [EdgeIndexedMultigraph.IndexedWalk.support_cons, hL, List.cons_append]⟩

private theorem mem_support_of_mem_edges {u w : α} (p : M.IndexedWalk u w) {e : E}
    (he : e ∈ p.edges) {x : α} (hx : x ∈ M.ends e) : x ∈ p.support := by
  induction p with
  | nil v => simp at he
  | @cons u v w e' he' p ih =>
    rw [EdgeIndexedMultigraph.IndexedWalk.edges_cons, List.mem_cons] at he
    rw [EdgeIndexedMultigraph.IndexedWalk.support_cons, List.mem_cons]
    rcases he with rfl | he
    · rw [he', Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by rw [support_eq_cons_tail p]; exact List.mem_cons_self)
    · exact Or.inr (ih he)

private theorem forall_mem_support {P : α → Prop} (hP : ∀ e, ∀ x ∈ M.ends e, P x) {u w : α}
    (p : M.IndexedWalk u w) (hu : P u) : ∀ x ∈ p.support, P x := by
  induction p with
  | nil v => simpa using hu
  | @cons u v w e he p ih =>
    intro x hx
    rw [EdgeIndexedMultigraph.IndexedWalk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih (hP e v (by rw [he]; exact Sym2.mem_mk_right u v)) x hx

/-- The cost of an indexed walk, with each edge costed by `d` at its endpoints. -/
private theorem pathFrom_support_tail {R : Type*} [AddCommMonoid R] {d : α → α → R}
    (hd : ∀ x y, d x y = d y x) {u w : α} (p : M.IndexedWalk u w) :
    pathFrom d u p.support.tail = (p.edges.map fun e => Sym2.lift ⟨d, hd⟩ (M.ends e)).sum := by
  induction p with
  | nil v => rfl
  | @cons u v w e he p ih =>
    rw [EdgeIndexedMultigraph.IndexedWalk.support_cons, List.tail_cons, support_eq_cons_tail p,
      EdgeIndexedMultigraph.IndexedWalk.edges_cons, List.map_cons, List.sum_cons, he,
      Sym2.lift_mk, ← ih]
    rfl

private theorem sum_map_edges_of_isEulerian {R : Type*} [AddCommMonoid R] [Fintype E]
    {u w : α} {p : M.IndexedWalk u w} (hp : p.IsEulerian) (f : E → R) :
    (p.edges.map f).sum = ∑ e, f e := by
  classical
  rw [← List.sum_toFinset f hp.1]
  congr 1
  ext e
  simpa using hp.2 e

end Walk

/-- Shortcutting keeps a sublist without repeated entries. -/
private theorem eraseDups_sublist_and_nodup {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.eraseDups.Sublist l ∧ l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    have ih := eraseDups_sublist_and_nodup (as.filter fun b => !b == a)
    rw [List.eraseDups_cons]
    refine ⟨(ih.1.trans List.filter_sublist).cons_cons a, List.nodup_cons.2 ⟨?_, ih.2⟩⟩
    rw [List.mem_eraseDups, List.mem_filter]
    simp
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun b => !b == a) as
  omega

/-- A minimum spanning tree costs at most any tour, for nonnegative costs. This is the argument
of `weight_le_tourCost`, which also assumes `d x x = 0`. -/
private theorem weight_le_tourCost_of_nonneg {α : Type*} {R : Type*} [AddCommMonoid R]
    [LinearOrder R] [IsOrderedAddMonoid R] {d : α → α → R} (hd : ∀ x y, 0 ≤ d x y) {V : List α}
    {r : α} {F : Forest α} (hT : IsMinSpanning d V r F) {H : List α} (hH : IsTour V H) :
    F.weight d r ≤ tourCost d H := by
  cases H with
  | nil =>
      have h1 := hT.1.2.length_eq
      have h2 : ([] : List α).length = V.length := List.Perm.length_eq hH.2
      rw [List.length_cons] at h1
      rw [List.length_nil] at h2
      omega
  | cons h t =>
      have hpath := hT.2 h (Forest.chain t) ⟨hH.1, by simpa using hH.2⟩
      rw [Forest.weight_chain] at hpath
      refine hpath.trans ?_
      simp only [tourCost, pathFrom_append]
      exact le_add_of_nonneg_right (by simp only [pathFrom, add_zero]; exact hd _ _)

-- Every run returns a tour of `V`, whatever the costs.
theorem ChristofidesRun.isTour_tour {α : Type*} {R : Type*} [DecidableEq α] [AddCommMonoid R]
    [LinearOrder R] {d : α → α → R} {V : List α} (run : ChristofidesRun d V) :
    IsTour V run.tour := by
  obtain ⟨r, F, hT, M, -, u, hu, c, hc⟩ := run
  simp only [ChristofidesRun.tour]
  have hnd := hT.nodup
  have hV : (r :: F.preorder).Perm V := hT.1.2
  have hO : ∀ x ∈ oddDegreeVertices r F hnd, x ∈ V := fun x hx =>
    hV.subset (List.mem_toFinset.1 (Finset.filter_subset _ _ hx))
  -- Every endpoint of an edge of `T ⊎ M`, and so every vertex of the circuit, lies in `V`.
  have hends : ∀ e, ∀ x ∈ (christofidesMultigraph r F hnd M).ends e, x ∈ V := by
    rintro (i | a) x hx
    · exact hV.subset (Forest.mem_of_mem_edges (List.get_mem _ i) hx)
    · change x ∈ s((a : α), (M.pairing a : α)) at hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hO _ (M.firsts_subset a.2)
      · exact hO _ (Finset.mem_sdiff.1 (M.pairing a).2).1
  have hsupp := forall_mem_support hends c hu
  -- Every vertex of `V` is visited: it is the start, or an endpoint of a tree edge.
  have hcover : ∀ x ∈ V, x ∈ c.support := by
    intro x hx
    by_cases hF : F = .nil
    · subst hF
      have hV1 : V = [r] := (List.singleton_perm.1 hV).symm
      have hx1 : x ∈ [r] := hV1 ▸ hx
      have hu1 : u ∈ [r] := hV1 ▸ hu
      obtain rfl := List.mem_singleton.1 hx1
      obtain rfl := List.mem_singleton.1 hu1
      rw [support_eq_cons_tail c]
      exact List.mem_cons_self
    · obtain ⟨e, he, hxe⟩ := Forest.exists_mem_edges_of_mem hF (hV.mem_iff.2 hx)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
      exact mem_support_of_mem_edges c (hc.2 (Sum.inl i)) hxe
  refine ⟨hT.1.1, (List.perm_ext_iff_of_nodup (eraseDups_sublist_and_nodup _).2 hT.1.1).2
    fun x => ?_⟩
  rw [List.mem_eraseDups]
  exact ⟨hsupp x, hcover x⟩

/-- **Christofides' algorithm is a 3/2-approximation for metric TSP.** Let $d$ be a cost function
on the vertices with values in a linearly ordered cancellative additive commutative monoid (such
as $\mathbb{N}$ or $\mathbb{R}$) that is symmetric, $d(x, y) = d(y, x)$, and satisfies the
triangle inequality $d(x, z) \le d(x, y) + d(y, z)$, for all vertices $x$, $y$, $z$. Let $V$ be a
list of vertices, and take any run of Christofides' algorithm on the complete graph on $V$ with
costs $d$: a minimum spanning tree $T$, a minimum-weight perfect matching $M$ on the vertices of
odd degree in $T$, an Euler circuit of the multigraph $T \uplus M$ at a vertex of $V$, and the
list $\tau$ obtained from the circuit by shortcutting repeated vertices. Then $\tau$ is a tour of
$V$, and $2\,d(\tau) \le 3\,d(H)$ for every tour $H$ of $V$. Here a tour of $V$ is a list $H$
such that the entries of $V$ are distinct and $H$ is a permutation of $V$. When $V$ has at least
three entries, these lists, read cyclically, are the Hamiltonian cycles of the complete graph on
$V$; for one or two entries they are the closed tours $(v)$ and $(u, v)$. The cost of a closed
tour $(x_0, \dots, x_k)$ is $d(x_0, \dots, x_k) = \sum_{i=1}^{k} d(x_{i-1}, x_i) + d(x_k, x_0)$.
So the resulting tour costs at most $\frac32$ times the cost of any Hamiltonian cycle, in
particular of an optimal tour. The sources state the bound for real costs; costs in any such
monoid, and lists of one or two vertices, are derived here.

Sources:
- [N. Christofides, *Worst-Case Analysis of a New Heuristic for the Travelling Salesman
  Problem* (Theorem 1, p. 2, and its proof, pp. 3–4; the proof gives a strict bound for positive
  costs and notes, p. 3, that zero-cost links turn it into $\le$)][christofides2022worstcase]
- [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (§2.4,
  Theorem 2.13, pp. 46–47)][williamson2011design] -/
theorem ChristofidesRun.three_halves_approx {α : Type*} {R : Type*} [DecidableEq α]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R] {d : α → α → R}
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z) {V : List α}
    (run : ChristofidesRun d V) :
    IsTour V run.tour ∧ ∀ H : List α, IsTour V H → 2 • tourCost d run.tour ≤ 3 • tourCost d H := by
  refine ⟨run.isTour_tour, fun H hH => ?_⟩
  have hnn := nonneg_of_symm_of_triangle hsymm htri
  obtain ⟨r, F, hT, M, hM, u, hu, c, hc⟩ := run
  simp only [ChristofidesRun.tour]
  have hnd := hT.nodup
  have hV : (r :: F.preorder).Perm V := hT.1.2
  have hTw : F.weight d r ≤ tourCost d H := weight_le_tourCost_of_nonneg hnn hT hH
  have hMw : 2 • M.weight d ≤ tourCost d H :=
    two_nsmul_weight_le_tourCost_of_subset hsymm htri
      (fun x hx => hH.2.mem_iff.2 (hV.subset (List.mem_toFinset.1 (Finset.filter_subset _ _ hx))))
      (even_card_oddDegreeVertices r F hnd) M hM
  cases c with
  | nil =>
    -- No edges: the tree is the single vertex `r`, and the only tour is `(r)`.
    have hF : F = .nil := by
      by_contra hF
      obtain ⟨e, he, -⟩ := Forest.exists_mem_edges_of_mem hF (List.mem_cons_self (a := r))
      obtain ⟨i, -⟩ := List.mem_iff_get.1 he
      simpa using hc.2 (Sum.inl i)
    subst hF
    have hV1 : V = [r] := (List.singleton_perm.1 hV).symm
    have hu1 : u ∈ [r] := hV1 ▸ hu
    have hH1 : H.Perm [r] := hV1 ▸ hH.2
    rw [List.perm_singleton.1 hH1]
    obtain rfl := List.mem_singleton.1 hu1
    simp only [EdgeIndexedMultigraph.IndexedWalk.support_nil, List.eraseDups_cons,
      List.filter_nil, List.eraseDups_nil]
    exact nsmul_le_nsmul_left (tourCost_nonneg hnn _) (by norm_num)
  | @cons _ v _ e he p =>
    -- The circuit costs `d(T) + d(M)`, and shortcutting does not increase the cost.
    obtain ⟨L, hL⟩ := exists_support_eq_append p
    have hcost : pathFrom d u (L ++ [u]) = F.weight d r + M.weight d := by
      have h1 := pathFrom_support_tail hsymm (EdgeIndexedMultigraph.IndexedWalk.cons e he p)
      rw [EdgeIndexedMultigraph.IndexedWalk.support_cons, List.tail_cons, hL] at h1
      rw [h1, sum_map_edges_of_isEulerian hc, Fintype.sum_sum_type,
        ← Forest.sum_map_edges d hsymm r F, ← Fin.sum_univ_fun_getElem]
      rfl
    have hshort : tourCost d (u :: p.support).eraseDups ≤ pathFrom d u (L ++ [u]) := by
      rw [hL, List.eraseDups_cons, List.filter_append]
      simp only [List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.append_nil, tourCost]
      exact pathFrom_append_singleton_le_of_sublist htri
        ((eraseDups_sublist_and_nodup _).1.trans List.filter_sublist) u u
    rw [EdgeIndexedMultigraph.IndexedWalk.support_cons]
    calc 2 • tourCost d (u :: p.support).eraseDups
        ≤ 2 • (F.weight d r + M.weight d) := nsmul_le_nsmul_right (hshort.trans hcost.le) 2
      _ = 2 • F.weight d r + 2 • M.weight d := nsmul_add _ _ _
      _ ≤ 2 • tourCost d H + tourCost d H := add_le_add (nsmul_le_nsmul_right hTw 2) hMw
      _ = 3 • tourCost d H := (succ_nsmul _ 2).symm

end Cslib.Algorithms.Lean.MetricTSP
