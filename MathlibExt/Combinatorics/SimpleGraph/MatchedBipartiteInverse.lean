/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.PathsBetween
public import MathlibExt.Combinatorics.Enumerative.LindstromGesselViennot
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Perm.List
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Inverting bipartite graphs with a unique perfect matching

Use the matching edges as column labels. The off-matching edges go from the left copy of
a label to the right copy of another. Directed paths in the contracted digraph represent
alternating paths in the bipartite graph. Matrix nonsingularity here is distinct from
signability to a nonnegative inverse adjacency matrix.
-/

namespace Digraph.MatchedPairs

open Finset SimpleGraph Matrix MetaMathlibExt
variable {V : Type*} (D : Digraph V)

private def cross {U W : Type*} (r : U → W → Prop) : U ⊕ W → U ⊕ W → Prop
  | .inl x, .inr y | .inr y, .inl x => r x y
  | _, _ => False

/-- **Bipartite graph in matched-pair coordinates.** Each label $i$ gives a left and a
right vertex joined by its matching edge. For distinct labels $i, j$, an arc $i\to j$
gives the edge from left $i$ to right $j$. A loop adds no edge to this simple graph.

Source: C. McLeman and E. McNicholas, [*Graph Invertibility*, §2, p. 3, Fig. 2](https://arxiv.org/pdf/1108.3588v1#page=3),
for the matched columns and the contraction, specialized to simple bipartite graphs. -/
@[expose] public def graph : SimpleGraph (V ⊕ V) where
  Adj p q := match p, q with
    | .inl i, .inr j | .inr j, .inl i => i = j ∨ D.Adj i j
    | _, _ => False
  symm := ⟨by rintro (i|i) (j|j) <;> exact id⟩
  loopless := ⟨by rintro (i|i) <;> exact id⟩

/-- **Decidable adjacency of matched pairs.** Equality of labels and adjacency of the
contracted digraph determine adjacency on the two copies of the vertex set.

Source: McLeman and McNicholas, [§2, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3),
for the matched-column graph model. -/
public instance instDecidableAdjGraph [DecidableEq V] [DecidableRel D.Adj] :
    DecidableRel (graph D).Adj := by
  rintro (i | i) (j | j) <;> dsimp [graph] <;> infer_instance

private def subgraph (p : Equiv.Perm V) (ok : ∀ i, i = p i ∨ D.Adj i (p i)) :
    (graph D).Subgraph where
  verts := Set.univ
  Adj := cross (fun i j => p i = j)
  adj_sub := by rintro (i|i) (j|j) h <;> first | exact h.elim | exact h ▸ ok _
  edge_vert := by simp
  symm := ⟨by rintro (i|i) (j|j) <;> exact id⟩

private lemma perfect (p : Equiv.Perm V) (ok) : (subgraph D p ok).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]; rintro (i|j)
  · refine ⟨.inr (p i), rfl, ?_⟩; rintro (k|k) hk
    · exact hk.elim
    · exact congrArg Sum.inr (Eq.symm hk)
  · refine ⟨.inl (p.symm j), p.apply_symm_apply j, ?_⟩; rintro (i|i) hi
    · exact congrArg Sum.inl (p.eq_symm_apply.mpr hi)
    · exact hi.elim

private lemma encode {M : (graph D).Subgraph} (hm : M.IsPerfectMatching) :
    ∃ (p : Equiv.Perm V) (ok : ∀ i, i = p i ∨ D.Adj i (p i)), subgraph D p ok = M := by
  classical
  have all := Subgraph.isPerfectMatching_iff.mp hm
  have l (i : V) : ∃! j : V, M.Adj (.inl i) (.inr j) := by
    obtain ⟨w, h, uniq⟩ := all (.inl i); cases w with
    | inl k => exact (M.adj_sub h).elim
    | inr j => exact ⟨j, h, fun k hk => Sum.inr.inj (uniq _ hk)⟩
  have r (j : V) : ∃! i : V, M.Adj (.inl i) (.inr j) := by
    obtain ⟨w, h, uniq⟩ := all (.inr j); cases w with
    | inr k => exact (M.adj_sub h).elim
    | inl i => exact ⟨i, h.symm, fun k hk => Sum.inl.inj (uniq _ hk.symm)⟩
  let p : Equiv.Perm V := {
    toFun i := (l i).exists.choose
    invFun j := (r j).exists.choose
    left_inv i := (r _).unique (r _).exists.choose_spec (l i).exists.choose_spec
    right_inv j := (l _).unique (l _).exists.choose_spec (r j).exists.choose_spec }
  have hp i : M.Adj (.inl i) (.inr (p i)) := (l i).exists.choose_spec
  have iffAdj i j : p i = j ↔ M.Adj (.inl i) (.inr j) := ⟨fun e => e ▸ hp i, (l i).unique (hp i)⟩
  refine ⟨p, fun i => M.adj_sub (hp i), Subgraph.ext hm.2.verts_eq_univ.symm ?_⟩
  funext i j; apply propext; cases i <;> cases j
  · exact ⟨False.elim, fun h => M.adj_sub h⟩
  · exact iffAdj ..
  · exact (iffAdj ..).trans (M.adj_comm ..)
  · exact ⟨False.elim, fun h => M.adj_sub h⟩

private lemma simple_route [Finite V] {i j : V} (r : Relation.ReflTransGen D.Adj i j) :
    (D.pathsBetween i j).Nonempty := by
  classical
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[j], mem_pathsBetween.mpr ⟨List.isChain_singleton j, List.nodup_singleton j,
      rfl, rfl⟩⟩
  | @head a k hik _ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨chain, nd, first, last⟩ := mem_pathsBetween.mp hp
    by_cases ha : a ∈ p
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      refine ⟨a :: t, mem_pathsBetween.mpr ⟨?_, ?_, rfl, ?_⟩⟩
      · exact chain.right_of_append
      · exact nd.sublist (List.sublist_append_right s (a :: t))
      · rw [← last, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a t)]
    · obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp first
      refine ⟨a :: k :: q, mem_pathsBetween.mpr ⟨List.isChain_cons_cons.mpr ⟨hik, chain⟩,
        List.nodup_cons.mpr ⟨ha, nd⟩, rfl, ?_⟩⟩
      rw [← last, List.getLast?_cons_cons]

private lemma uniq_perm_iff [Finite V] (irr : ∀ i, ¬D.Adj i i) :
    (∀ (p : Equiv.Perm V), (∀ i, i = p i ∨ D.Adj i (p i)) → ∀ i, p i = i) ↔ D.IsAcyclic := by
  classical
  constructor
  · intro unique a cycle
    obtain ⟨b, reach, edge⟩ := Relation.TransGen.tail'_iff.mp cycle
    obtain ⟨l, mem⟩ := simple_route D reach
    obtain ⟨chain, nd, head, last⟩ := mem_pathsBetween.mp mem
    cases l with
    | nil => simp at head
    | cons u t =>
      have ue : u = a := by simpa using head
      subst u
      let p := (a :: t).formPerm
      have last_eq : (a :: t).getLast (by simp) = b := by
        rwa [List.getLast?_eq_some_getLast (by simp), Option.some.injEq] at last
      have ok (i : V) : i = p i ∨ D.Adj i (p i) := by
        by_cases m : i ∈ a :: t
        · right; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
          rw [show p (a :: t)[k] = _ from List.formPerm_apply_getElem _ nd k hk]
          by_cases next : k + 1 < (a :: t).length
          · simpa only [Nat.mod_eq_of_lt next] using List.isChain_iff_getElem.mp chain k next
          · have eq : k = t.length := by simp at hk next; omega
            subst k; simpa [← last_eq, List.getLast_eq_getElem] using edge
        · exact .inl (List.formPerm_apply_of_notMem m).symm
      have wrap : p b = a := last_eq ▸ List.formPerm_apply_getLast a t
      exact irr a ((show b = a from (unique p ok b).symm.trans wrap) ▸ edge)
  · intro ac p ok i
    let := Fintype.ofFinite V
    obtain ⟨o, topo⟩ := ac.exists_isTopologicalOrder
    let r (v : V) := (o v).val
    have le (x : V) : r x ≤ r (p x) := (ok x).elim (fun e => e ▸ le_rfl) (fun h => (topo h).le)
    by_contra ne
    have lt : r i < r (p i) := lt_of_le_of_ne (le i) (fun h => ne (o.injective (Fin.ext h.symm)))
    exact (Finset.sum_lt_sum (fun x _ => le x) ⟨i, mem_univ _, lt⟩).ne (Equiv.sum_comp p r).symm

/-- **Unique perfect matching exactly for an acyclic contraction.** For a finite loopless
digraph $D$, the bipartite graph in matched-pair coordinates has exactly one perfect
matching if and only if $D$ is acyclic. Uniqueness is among actual spanning matching
subgraphs, not just among nonzero terms of a determinant.

Sources:
- Guohun Zhu, [Definition 2 and Theorem 3, pp. 2–3](https://arxiv.org/pdf/1009.5435v1#page=2),
  and [Theorem 7, p. 4](https://arxiv.org/pdf/1009.5435v1#page=4), for the directed contraction
  and the characterization by absence of a directed cycle. In the perfect case every vertex
  belongs to a matched pair. Here the empty and one-pair cases are included.
- McLeman and McNicholas, [§2, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3), for the
  matched-column picture and its topological order. -/
public theorem unique_perfect_iff [Finite V] (irr : ∀ i, ¬D.Adj i i) :
    (∃! M : (graph D).Subgraph, M.IsPerfectMatching) ↔ D.IsAcyclic := by
  rw [← uniq_perm_iff D irr]; let idp : Equiv.Perm V := Equiv.refl _
  have ok (i : V) : i = idp i ∨ D.Adj i (idp i) := .inl rfl
  constructor
  · intro one p hp i
    have eq := one.unique (perfect D p hp) (perfect D idp ok)
    have edge : (subgraph D p hp).Adj (.inl i) (.inr (p i)) := rfl
    rw [eq] at edge; exact Eq.symm edge
  · intro all; refine ⟨subgraph D idp ok, perfect D idp ok, ?_⟩
    intro M hm; obtain ⟨p, hp, rfl⟩ := encode D hm
    obtain rfl : p = idp := Equiv.ext (all p hp); rfl

variable {R : Type*} [CommRing R]

/-- **Weighted biadjacency in matched columns.** The matrix is the diagonal matrix with entries
$d_i$ plus the full arc-weight matrix: an arc $i\to j$ contributes $w_{ij}$ in row $i$, column
$j$. Its diagonal entry is $d_i+w_{ii}$ when there is a loop at $i$, and $d_i$ otherwise. In
particular the diagonal is $d$ for loopless contractions, including the acyclic case.

Sources:
- Bapat and Ghorbani, [§2, Theorem 1, (1), pp. 2–3](https://arxiv.org/pdf/1303.2177v1#page=2)
  and [(4), p. 4](https://arxiv.org/pdf/1303.2177v1#page=4), define the weighted matrix with
  invertible matching weights for the inverse formula. In acyclic matched-pair coordinates,
  topological ordering makes it triangular. Their graph omits zero-weight arcs; keeping them
  contributes zero to each path product that uses one.
- McLeman and McNicholas, [§2, Theorem 2.1, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3) and
  [(1)–(2), p. 4](https://arxiv.org/pdf/1108.3588v1#page=4), for the unweighted block. -/
@[expose] public def biadjacency [DecidableEq V] [DecidableRel D.Adj]
    (d : V → R) (w : V → V → R) : Matrix V V R :=
  Matrix.diagonal d + Matrix.of (fun i j => if D.Adj i j then w i j else 0)

/-- **Sum of products along contracted paths.** Sum the edge-weight products over all
vertex-simple directed paths from $i$ to $j$. The one-vertex path contributes one.

Source: McLeman and McNicholas, [§2, equation (2), p. 4](https://arxiv.org/pdf/1108.3588v1#page=4),
for the signed path sum. This definition uses arbitrary weights and the existing directed
path set and path-product definitions. -/
public noncomputable def pathMatrix [Finite V] (w : V → V → R) : Matrix V V R :=
  Matrix.of (fun i j => ∑ p ∈ D.pathsBetween i j, lgvPathWeight w p)

private lemma recurrence [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (ac : D.IsAcyclic)
    (w : V → V → R) (i j : V) : pathMatrix D w i j = (if i = j then 1 else 0) +
      ∑ k ∈ univ.filter (D.Adj i), w i k * pathMatrix D w k j := by
  classical
  let P := D.pathsBetween i j
  let next := univ.filter (D.Adj i)
  let Q := next.sigma (fun k => D.pathsBetween k j)
  have long : ∑ z ∈ Q, w i z.1 * lgvPathWeight w z.2 =
      ∑ p ∈ P.filter (fun p => p ≠ [i]), lgvPathWeight w p := by
    apply sum_bij (fun z _ => i :: z.2)
    · rintro ⟨k, p⟩ hz; obtain ⟨a, b⟩ := mem_sigma.mp hz; have edge := (mem_filter.mp a).2
      obtain ⟨hc, nd, head, last⟩ := mem_pathsBetween.mp b
      cases p with
      | nil => simp at head
      | cons m tail =>
        have eq : m = k := by simpa using head
        subst m
        have chain := List.IsChain.cons_cons edge hc
        exact mem_filter.mpr ⟨mem_pathsBetween.mpr
          ⟨chain, ac.nodup_of_isChain chain, rfl, by simpa using last⟩, by simp⟩
    · rintro ⟨k, p⟩ h ⟨l, q⟩ g eq; obtain rfl : p = q := (List.cons.inj eq).2
      have hp := (mem_pathsBetween.mp (mem_sigma.mp h).2).2.2.1
      have hq := (mem_pathsBetween.mp (mem_sigma.mp g).2).2.2.1
      obtain rfl := Option.some.inj (hp.symm.trans hq); rfl
    · intro p hp; obtain ⟨mem, ne⟩ := mem_filter.mp hp
      obtain ⟨hc, nd, head, last⟩ := mem_pathsBetween.mp mem
      cases p with
      | nil => simp at head
      | cons z t =>
        have eq : z = i := by simpa using head
        subst z; cases t with
        | nil => exact (ne rfl).elim
        | cons k t =>
          obtain ⟨edge, chain⟩ := List.isChain_cons_cons.mp hc
          exact ⟨⟨k, k :: t⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, edge⟩,
            mem_pathsBetween.mpr ⟨chain, nd.of_cons, rfl, by simpa using last⟩⟩, rfl⟩
    · rintro ⟨k, p⟩ hz; have head := (mem_pathsBetween.mp (mem_sigma.mp hz).2).2.2.1
      cases p with
      | nil => simp at head
      | cons z t => have eq : z = k := by simpa using head
                    subst z; rfl
  have short : (∑ p ∈ P.filter (fun p => p = [i]), lgvPathWeight w p) = if i = j then 1 else 0 := by
    rw [sum_filter]; by_cases eq : i = j
    · subst j; simp [P, D.pathsBetween_self, lgvPathWeight]
    · have no : [i] ∉ P := by simp [P, mem_pathsBetween, eq]
      simp [no, eq]
  change ∑ p ∈ P, lgvPathWeight w p = _
  rw [← sum_filter_add_sum_filter_not P (fun p => p = [i]), short, ← long, Finset.sum_sigma]
  congr 1; apply sum_congr rfl; intro k _
  change (∑ p ∈ D.pathsBetween k j, w i k * lgvPathWeight w p) = _
  rw [← mul_sum]; rfl

private abbrev signed (d : V → Rˣ) (w : V → V → R) := fun i j => -(↑(d i)⁻¹ : R) * w i j

/-- **Weighted inverse biadjacency from alternating paths.** For an acyclic contracted
digraph and unit matching weights $d_i$, the inverse entry in row $i$, column $j$ is
$d_j^{-1}$ times the sum of path products with step weight $-d_u^{-1}w_{uv}$. In
particular, no division by the off-matching weights is necessary.

Sources:
- Bapat and Ghorbani, [§2, Theorem 1, (1), pp. 2–3](https://arxiv.org/pdf/1303.2177v1#page=2)
  and [(4), p. 4](https://arxiv.org/pdf/1303.2177v1#page=4), prove the weighted alternating-path
  formula even for a possibly noncommutative ring. A contracted path of $k$ arcs lifts to $2k+1$
  edges, so its sign is $(-1)^k$ and the ordered product includes the inverse matching weight at
  each end. Here that product is written in contracted coordinates over a commutative ring. Zero
  arc weights are allowed: any path using one contributes zero.
- McLeman and McNicholas, [§2, Theorem 2.1, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3) and
  [(1)–(2), p. 4](https://arxiv.org/pdf/1108.3588v1#page=4), for integral block inversion and
  the unweighted path formula. Bapat and Ghorbani,
  [p. 4](https://arxiv.org/pdf/1303.2177v1#page=4), identify their unweighted case with Barik,
  Neumann and Pati, Lemma 2.1. -/
public theorem biadjacency_inverse [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (ac : D.IsAcyclic) (d : V → Rˣ) (w : V → V → R) : (biadjacency D (fun i => (d i : R)) w)⁻¹ =
      Matrix.of (fun i j =>
        pathMatrix D (fun u v => -(↑(d u)⁻¹ : R) * w u v) i j * (↑(d j)⁻¹ : R)) := by
  let P := pathMatrix D (signed d w)
  let B := biadjacency D (fun i => (d i : R)) w
  let C := Matrix.of (fun i j => P i j * (↑(d j)⁻¹ : R))
  change B⁻¹ = C; apply Matrix.inv_eq_right_inv; ext i j
  have first := recurrence D ac (signed d w) i j
  have sc : ∑ k ∈ univ.filter (D.Adj i), signed d w i k * P k j =
      -(↑(d i)⁻¹ : R) * ∑ k ∈ univ.filter (D.Adj i), w i k * P k j := by
    rw [mul_sum]; apply sum_congr rfl; intro _ _; apply mul_assoc
  change P i j = _ + ∑ k ∈ univ.filter (D.Adj i), signed d w i k * P k j at first
  rw [sc] at first
  have expand : (B * C) i j =
      ((d i : R) * P i j + ∑ k ∈ univ.filter (D.Adj i), w i k * P k j) * (↑(d j)⁻¹ : R) := by
    dsimp only [B, biadjacency]
    rw [Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, C, Matrix.of_apply]
    rw [add_mul, sum_mul, sum_filter]; simp only [ite_mul, zero_mul, mul_assoc]
  rw [expand, first, mul_add, ← mul_assoc (↑(d i) : R) (-↑(d i)⁻¹), mul_neg, Units.mul_inv]
  by_cases eq : i = j <;> simp [Matrix.one_apply, eq]

/-- **Determinant of a matched biadjacency matrix.** For an acyclic contraction, the
determinant is the product of the matching weights. This needs no invertibility of any
weight, and is valid over an arbitrary commutative ring.

Source: McLeman and McNicholas, [Theorem 2.1, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3),
for the determinant one in the unit-diagonal case; the product here allows other weights. -/
public theorem det_biadjacency [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (ac : D.IsAcyclic)
    (d : V → R) (w : V → V → R) : (biadjacency D d w).det = ∏ i, d i := by
  classical
  obtain ⟨o, order⟩ := ac.exists_isTopologicalOrder
  let B := biadjacency D d w
  have upper : (B.reindex o o).IsUpperTriangular := by
    intro i j lt
    have ne : o.symm i ≠ o.symm j := o.symm.injective.ne (ne_of_gt lt)
    have no : ¬D.Adj (o.symm i) (o.symm j) := fun edge =>
      (not_lt_of_gt lt) (by simpa using order edge)
    simp [B, Matrix.reindex_apply, biadjacency, ne, no]
  calc B.det = (B.reindex o o).det := (Matrix.det_reindex_self o B).symm
       _ = ∏ i, (B.reindex o o) i i := Matrix.det_of_isUpperTriangular upper
       _ = ∏ i, d i := by simpa [B, Matrix.reindex_apply, biadjacency, ac.irrefl] using
           (Equiv.prod_comp o.symm d)

variable {U : Type*}

/-- **Contraction of named matching edges.** For a simple graph with vertices labeled
by two disjoint copies of $V$, delete the diagonal pairs and put an arc $i\to j$ whenever
left $i$ is adjacent to right $j$. Only cross edges enter this definition.

Source: McLeman and McNicholas, [§2, p. 3, Fig. 2](https://arxiv.org/pdf/1108.3588v1#page=3). -/
@[expose] public def contract (G : SimpleGraph U) (label : V ⊕ V ≃ U) : Digraph V where
  Adj i j := i ≠ j ∧ G.Adj (label (.inl i)) (label (.inr j))

/-- **Reconstruction from a matching-aligned bipartition.** If neither side has an internal
edge and each diagonal pair is an edge, contraction and expansion recover the given graph
up to its specified vertex labeling. These hypotheses do not require uniqueness.

Source: McLeman and McNicholas, [§2, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3),
for reconstruction from the matched columns. -/
public def reconstruct (G : SimpleGraph U) (label : V ⊕ V ≃ U)
    (left : ∀ i j, ¬G.Adj (label (.inl i)) (label (.inl j)))
    (right : ∀ i j, ¬G.Adj (label (.inr i)) (label (.inr j)))
    (diag : ∀ i, G.Adj (label (.inl i)) (label (.inr i))) : graph (contract G label) ≃g G where
  toEquiv := label
  map_rel_iff' := by
    rintro (i|i) (j|j)
    · exact iff_false_intro (left i j)
    · change _ ↔ i = j ∨ i ≠ j ∧ _; by_cases eq : i = j <;> simp [eq, diag]
    · rw [G.adj_comm]; change _ ↔ j = i ∨ j ≠ i ∧ _; by_cases eq : j = i <;> simp [eq, diag]
    · exact iff_false_intro (right i j)

private lemma const_prod (c : R) : ∀ (p : List V), lgvPathWeight (fun _ _ => c) p = c^(p.length - 1)
  | [] => by simp [lgvPathWeight]
  | [_] => by simp [lgvPathWeight]
  | i :: j :: t => by rw [lgvPathWeight, const_prod c (j :: t)]; simp [pow_succ, mul_comm]

/-- **Parity imbalance of alternating paths.** For unit edge weights and a unique perfect
matching, each integral inverse biadjacency entry is the number of contracted paths with
an even number of arcs minus the number with an odd number. A zero entry can therefore
mean cancellation, not just absence of a path.

Sources:
- McLeman and McNicholas, [§2, Theorem 2.1, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3) and
  [(1)–(2), p. 4](https://arxiv.org/pdf/1108.3588v1#page=4), for the even-minus-odd count on the
  contraction. Yang and Ye, [Theorem 2.4, pp. 5–6](https://arxiv.org/pdf/1611.06535v1#page=5),
  give the corresponding unweighted alternating-path sum in the original graph. -/
public theorem inverse_even_sub_odd [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (ac : D.IsAcyclic)
    (i j : V) : (biadjacency D (fun _ => (1 : ℤ)) (fun _ _ => 1))⁻¹ i j =
      (((D.pathsBetween i j).filter (fun p => Even (p.length - 1))).card : ℤ) -
      ((D.pathsBetween i j).filter (fun p => Odd (p.length - 1))).card := by
  have form := biadjacency_inverse D ac (fun _ => (1 : ℤˣ)) (fun _ _ => 1)
  simp only [Units.val_one, inv_one, mul_one] at form
  rw [form]; change (∑ p ∈ D.pathsBetween i j, lgvPathWeight (fun _ _ => (-1 : ℤ)) p) = _
  simp_rw [const_prod]; let P := D.pathsBetween i j
  have poly (p : List V) : (-1 : ℤ)^(p.length - 1) =
      (if Even (p.length - 1) then 1 else 0) - (if Odd (p.length - 1) then 1 else 0) := by
    rcases Nat.even_or_odd (p.length - 1) with h | h
    · simp [h, h.neg_one_pow, ← Nat.not_even_iff_odd]
    · simp [h, h.neg_one_pow, ← Nat.not_odd_iff_even]
  simp_rw [poly]; rw [sum_sub_distrib, sum_boole, sum_boole]

private lemma adj_blocks [DecidableEq V] [DecidableRel D.Adj] [DecidableRel (graph D).Adj]
    (ac : D.IsAcyclic) : (graph D).adjMatrix R =
      let B := biadjacency D (fun _ => (1 : R)) (fun _ _ => 1)
      Matrix.fromBlocks 0 B B.transpose 0 := by
  classical
  have crossEq (i j : V) : (if i = j ∨ D.Adj i j then (1 : R) else 0) =
      biadjacency D (fun _ => (1 : R)) (fun _ _ => 1) i j := by
    by_cases h : i = j <;> by_cases e : D.Adj i j <;>
      simp_all [biadjacency, ac.irrefl]
  ext p q; rw [adjMatrix_apply]; cases p <;> cases q <;> simp only [graph,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply]
  · exact ite_eq_right (fun h : False => h)
  · rename_i i j; rw [← crossEq i j]; split <;> simp_all
  · rename_i j i; rw [← crossEq i j]; split <;> simp_all
  · exact ite_eq_right (fun h : False => h)

/-- **Full inverse adjacency matrix of a uniquely matched bipartite graph.** With the
matched-pair ordering, the two diagonal blocks of the inverse are zero. The lower-left
block is the signed path matrix of the contraction, and the upper-right is its transpose.
The equality holds over the integers, not merely over the rationals.

Source: McLeman and McNicholas, [Theorem 2.1 and equation (2), pp. 3–4](https://arxiv.org/pdf/1108.3588v1#page=3),
for the bipartite adjacency inverse. -/
public theorem adjacency_inverse [Fintype V] [DecidableEq V] [DecidableRel (graph D).Adj]
    (ac : D.IsAcyclic) : ((graph D).adjMatrix ℤ)⁻¹ =
    let C := pathMatrix D (fun _ _ => (-1 : ℤ)); Matrix.fromBlocks 0 C.transpose C 0 := by
  classical
  let B := biadjacency D (fun _ => (1 : ℤ)) (fun _ _ => 1)
  let C := pathMatrix D (fun _ _ => (-1 : ℤ))
  have eq : B⁻¹ = C := by
    ext i j; have f := congrArg (fun M : Matrix V V ℤ => M i j)
      (biadjacency_inverse D ac (fun _ => (1 : ℤˣ)) (fun _ _ => 1))
    simpa [B, C] using f
  have unit : IsUnit B.det := by simp [B, det_biadjacency D ac]
  have bc : B*C = 1 := eq ▸ B.mul_nonsing_inv unit
  have cb : C*B = 1 := eq ▸ B.nonsing_inv_mul unit
  have tt : B.transpose * C.transpose = 1 := by simpa using congrArg Matrix.transpose cb
  have blocks : (graph D).adjMatrix ℤ = Matrix.fromBlocks 0 B B.transpose 0 := adj_blocks D ac
  change _ = Matrix.fromBlocks 0 C.transpose C 0
  rw [blocks]; apply Matrix.inv_eq_right_inv
  simp [Matrix.fromBlocks_multiply, bc, tt, Matrix.fromBlocks_one]

/-- **Finite walk-sum evaluation for a DAG.** Form the arc-weight matrix $E$ (zero on
non-arcs), and sum $I+E+\cdots+E^{n-1}$, where $n$ is the number of labels. This is a
finite matrix calculation, requiring no enumeration of lists of paths.

Source: McLeman and McNicholas, [§2, p. 4, expansion preceding equation (1)](https://arxiv.org/pdf/1108.3588v1#page=4),
for the nilpotent expansion with signed unit weights. -/
@[expose] public def walkSum [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (w : V → V → R) : Matrix V V R :=
  ∑ k ∈ range (Fintype.card V), (Matrix.of (fun i j => if D.Adj i j then w i j else 0)) ^ k

/-- **Path enumeration equals a finite geometric sum.** For every acyclic weighted digraph,
the finite matrix walk sum and the sums of products over vertex-simple paths agree, including
the diagonal contribution of the one-vertex paths. The formula includes the empty digraph.

Source: McLeman and McNicholas, [§2, equations (1)–(2), p. 4](https://arxiv.org/pdf/1108.3588v1#page=4),
for the signed unit-weight case; arbitrary edge weights are allowed here. -/
public theorem walkSum_eq_pathMatrix [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (ac : D.IsAcyclic)
    (w : V → V → R) : walkSum D w = pathMatrix D w := by
  let E := Matrix.of (fun i j => if D.Adj i j then w i j else 0)
  obtain ⟨o, topo⟩ := ac.exists_isTopologicalOrder
  have zero (m : ℕ) (i j : V) (h : (o j).val < (o i).val + m) : (E^m) i j = 0 := by
    induction m generalizing i j with
    | zero => have ne : i ≠ j := by rintro rfl; omega
              simp [ne]
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]; apply sum_eq_zero; intro k _; by_cases edge : D.Adj k j
      · have lt : (o k).val < (o j).val := topo edge
        rw [ih i k (by omega), zero_mul]
      · simp [E, edge]
  have nil : E ^ Fintype.card V = 0 := by ext i j; exact zero _ i j (by have := (o j).isLt; omega)
  have right : (1 - E) * walkSum D w = 1 := by
    change (1-E) * (∑ k ∈ range _, E^k) = _; rw [mul_neg_geom_sum, nil, sub_zero]
  have B : biadjacency D (fun _ => (1 : R)) (fun i j => -w i j) = 1-E := by
    ext i j; by_cases edge : D.Adj i j <;>
      simp [biadjacency, E, edge, Matrix.sub_apply, sub_eq_add_neg]
  have inv := biadjacency_inverse D ac (fun _ => (1 : Rˣ)) (fun i j => -w i j)
  rw [show (fun _ : V => ((1 : Rˣ) : R)) = (fun _ => 1) from rfl, B,
    Matrix.inv_eq_right_inv right] at inv
  ext i j; simpa using congrArg (fun M : Matrix V V R => M i j) inv

/-- **Noncrossing minors of the weighted inverse.** Select source rows and sink columns
in an order in which every pair of crossed routes meets. The corresponding determinant
of the inverse biadjacency equals the sum over vertex-disjoint, order-preserving path
families of their signed normalized path weights, multiplied by the product of inverse
matching weights at the sinks. No planar embedding is part of the hypotheses.

Sources:
- Bapat and Ghorbani, [§2, Theorem 1, (1), pp. 2–3](https://arxiv.org/pdf/1303.2177v1#page=2)
  and [(4), p. 4](https://arxiv.org/pdf/1303.2177v1#page=4), for the weighted inverse entries,
  equivalently products along contracted paths with inverse matching weights at the sinks.
- Fomin and Zelevinsky,
  [*Total positivity: tests and parametrizations*, Lemma 1, pp. 2–3](https://arxiv.org/pdf/math/9912128v1#page=2),
  give the disjoint-path minor formula for planar networks, following Lindström, Karlin–McGregor
  and Gessel–Viennot. The identity here applies weighted LGV to the normalized path matrix under
  the stated crossing hypothesis and factors out the sink weights. -/
public theorem inverse_minor [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (ac : D.IsAcyclic) (d : V → Rˣ) (w : V → V → R) {n : ℕ} (s t : Fin n → V)
    (crossing : ∀ i j k l : Fin n, i < j → l < k → ∀ p ∈ D.pathsBetween (s i) (t k),
      ∀ q ∈ D.pathsBetween (s j) (t l), ∃ v : V, v ∈ p ∧ v ∈ q) :
    let F := (Fintype.piFinset (fun i => D.pathsBetween (s i) (t i))).filter
      (fun f => ∀ i j, i ≠ j → Disjoint (f i).toFinset (f j).toFinset)
    (((biadjacency D (fun i => (d i : R)) w)⁻¹).submatrix s t).det =
      (∑ f ∈ F, ∏ i, lgvPathWeight (fun u v => -(↑(d u)⁻¹ : R) * w u v) (f i)) *
        ∏ i, (↑(d (t i))⁻¹ : R) := by
  classical
  intro F; let z := signed d w; let P := (pathMatrix D z).submatrix s t
  have mat : (((biadjacency D (fun i => (d i : R)) w)⁻¹).submatrix s t) =
      P * Matrix.diagonal (fun i => (↑(d (t i))⁻¹ : R)) := by
    rw [biadjacency_inverse D ac]; ext i j; rw [Matrix.mul_diagonal]; rfl
  rw [mat, Matrix.det_mul, Matrix.det_diagonal]; congr 1; symm
  obtain ⟨o, order⟩ := ac.exists_isTopologicalOrder
  apply lindstrom_gessel_viennot_weighted n D.Adj s t (fun v => (o v).val) (fun _ _ h => order h)
    (fun i j => D.pathsBetween (s i) (t j)) ?_ z P (fun _ _ => rfl) crossing F ?_
  · intro i j p; rw [mem_pathsBetween]; constructor
    · rintro ⟨chain, _, head, last⟩; exact ⟨head, last, chain⟩
    · rintro ⟨head, last, chain⟩; exact ⟨chain, ac.nodup_of_isChain chain, head, last⟩
  · intro f; simp [F]

/-- **Oppositely signed endpoints remove all cancellations.** Suppose the contracted
DAG carries signs $s_i\in\{-1, 1\}$ opposite on every arc. For unit edge weights, signing
the inverse biadjacency entry by $s_i s_j$ gives the total number of directed paths from
$i$ to $j$. In particular all signed entries are nonnegative; this sufficient condition
is on the contraction, not merely on the original bipartite graph.

Sources:
- Godsil, [*Inverses of trees* (1985), abstract](https://doi.org/10.1007/BF02579440), gives
  signability for trees with a perfect matching. The sufficient condition for a bipartite graph
  whose matching contraction is bipartite is Godsil’s result as stated by
  [Yang and Ye, Theorem 1.2, p. 2](https://arxiv.org/pdf/1611.06535v1#page=2).
- McLeman and McNicholas,
  [Corollary 3.8 and proof, p. 7](https://arxiv.org/pdf/1108.3588v1#page=7), give the entrywise
  count: all paths between two fixed labels have the same parity, so the absolute inverse entry
  is the total number of such paths. -/
public theorem signed_inverse_counts_paths [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (ac : D.IsAcyclic) (s : V → ℤ) (sq : ∀ i, s i * s i = 1) (opp : ∀ i j, D.Adj i j → s i = -s j)
    (i j : V) : s i * (biadjacency D (fun _ => (1 : ℤ)) (fun _ _ => 1))⁻¹ i j * s j =
      (D.pathsBetween i j).card := by
  have each (a : V) (l : List V) (chain : (a :: l).IsChain D.Adj) :
      lgvPathWeight (fun _ _ => (-1 : ℤ)) (a :: l) = s a * s ((a :: l).getLast (by simp)) := by
    induction l generalizing a with
    | nil => simpa [lgvPathWeight] using (sq a).symm
    | cons b l ih =>
      obtain ⟨edge, tail⟩ := List.isChain_cons_cons.mp chain
      rw [lgvPathWeight, ih b tail, opp a b edge]; simp
  have form := biadjacency_inverse D ac (fun _ => (1 : ℤˣ)) (fun _ _ => 1)
  simp only [Units.val_one, inv_one, mul_one] at form
  rw [form]; simp only [Matrix.of_apply]
  change s i * (∑ p ∈ D.pathsBetween i j, lgvPathWeight _ p) * s j = _
  rw [mul_sum, sum_mul]; calc
    _ = ∑ _p ∈ D.pathsBetween i j, (1 : ℤ) := by
      apply sum_congr rfl; intro p hp; obtain ⟨chain, _, head, last⟩ := mem_pathsBetween.mp hp
      cases p with
      | nil => simp at head
      | cons a l =>
        have eq : a = i := by simpa using head
        subst a; rw [each i l chain, show (i :: l).getLast (by simp) = j by
          rwa [List.getLast?_eq_some_getLast (by simp), Option.some.injEq] at last]
        calc s i * (s i * s j) * s j = (s i*s i)*(s j*s j) := by ring
             _ = _ := by rw [sq, sq, one_mul]
    _ = _ := by simp

/-- **Perfect matchings as admissible permutations of matched columns.** For any digraph,
perfect matching subgraphs of the associated bipartite graph are in bijection with
permutations $p$ which either fix $i$ or send it along an arc $i\to p(i)$ at every label.
The diagonal matching corresponds to the identity. This does not require acyclicity.

Source: McLeman and McNicholas, [§2, matched-column description, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3).
The bijection states the matching interpretation before imposing uniqueness. -/
public noncomputable def perfectMatchingEquiv :
    {M : (graph D).Subgraph // M.IsPerfectMatching} ≃
      {p : Equiv.Perm V // ∀ i, i = p i ∨ D.Adj i (p i)} := by
  symm
  let f (q : {p : Equiv.Perm V // ∀ i, i = p i ∨ D.Adj i (p i)}) :=
    (⟨subgraph D q.val q.prop, perfect D q.val q.prop⟩ :
      {M : (graph D).Subgraph // M.IsPerfectMatching})
  apply Equiv.ofBijective f; constructor
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ eq; apply Subtype.ext; apply Equiv.ext; intro i
    have adj : (subgraph D p hp).Adj (.inl i) (.inr (p i)) := rfl
    rw [show subgraph D p hp = subgraph D q hq from congrArg Subtype.val eq] at adj
    exact Eq.symm adj
  · rintro ⟨M, hm⟩; obtain ⟨p, hp, rfl⟩ := encode D hm; exact ⟨⟨p, hp⟩, rfl⟩

private def sign (b : Bool) : ℤ := if b then -1 else 1

/-- **Signing the whole inverse reduces to signing the contracted inverse.** A diagonal
signing makes the full integral inverse adjacency matrix entrywise nonnegative if and only
if the signed path matrix of the contraction admits such a signing. In any successful
signing, matched partners have equal signs because their inverse entry is one.

Source: McLeman and McNicholas, [Theorem 2.2, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3),
for the equivalence of signability of the two matrices. Boolean labels encode the two signs. -/
public theorem inverse_signable_iff [Fintype V] [DecidableEq V] [DecidableRel (graph D).Adj]
    (ac : D.IsAcyclic) :
    (∃ c : V ⊕ V → Bool, ∀ i j, if c i = c j then 0 ≤ ((graph D).adjMatrix ℤ)⁻¹ i j else
      ((graph D).adjMatrix ℤ)⁻¹ i j ≤ 0) ↔
    (∃ c : V → Bool, ∀ i j, if c i = c j then 0 ≤ pathMatrix D (fun _ _ => (-1 : ℤ)) i j else
      pathMatrix D (fun _ _ => (-1 : ℤ)) i j ≤ 0) := by
  classical
  rw [adjacency_inverse D ac]; let C := pathMatrix D (fun _ _ => (-1 : ℤ))
  have diag (i : V) : C i i = 1 := by simp [C, pathMatrix, D.pathsBetween_self, lgvPathWeight]
  constructor
  · rintro ⟨c, h⟩
    have eq (i : V) : c (.inr i) = c (.inl i) := by
      by_contra ne; have z := h (.inr i) (.inl i)
      change (if c (.inr i) = c (.inl i) then 0 ≤ C i i else C i i ≤ 0) at z; simp [ne, diag] at z
    exact ⟨fun i => c (.inl i), fun i j => by
      simpa only [Matrix.fromBlocks_apply₂₁, eq] using h (.inr i) (.inl j)⟩
  · rintro ⟨c, h⟩; refine ⟨Sum.elim c c, ?_⟩; rintro (i|i) (j|j)
    · simp
    · simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
        eq_comm (a := c i)] using h j i
    · exact h i j
    · simp

/-- **Double absolute inversion for a signable matched graph.** Let $B$ be its integral
unit-weight biadjacency matrix. If the signs of $B^{-1}$ can be switched by a common
diagonal signing to its entrywise absolute value, then the entrywise absolute value of
$|B^{-1}|^{-1}$ is exactly $B$. Absolute values are taken entry by entry, not as a norm.

Source: McLeman and McNicholas, [Theorem 2.9, pp. 5–6](https://arxiv.org/pdf/1108.3588v1#page=5),
for double parity closure of signable graphs, stated here on the matched biadjacency block. -/
public theorem double_absolute_inverse [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (ac : D.IsAcyclic) : let B := biadjacency D (fun _ => (1 : ℤ)) (fun _ _ => 1)
    (∃ c : V → Bool, ∀ i j, if c i = c j then 0 ≤ B⁻¹ i j else B⁻¹ i j ≤ 0) →
      Matrix.of (fun i j => |((Matrix.of (fun u v => |B⁻¹ u v|))⁻¹) i j|) = B := by
  intro B ⟨c, h⟩; let S : Matrix V V ℤ := Matrix.diagonal (fun i => sign (c i))
  have ss : S*S = 1 := by
    rw [show S*S = _ from Matrix.diagonal_mul_diagonal _ _]; ext i j
    by_cases eq : i = j
    · subst j; cases hi : c i <;> simp [hi, sign]
    · simp [eq]
  have eq : Matrix.of (fun u v => |B⁻¹ u v|) = S * B⁻¹ * S := by
    ext i j; simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    have z := h i j; cases a : c i <;> cases b : c j <;>
      simp_all [sign, abs_of_nonneg, abs_of_nonpos]
  have det : IsUnit B.det := by simp [B, det_biadjacency D ac]
  have inv : (S*B⁻¹*S)⁻¹ = S*B*S := by
    apply Matrix.inv_eq_right_inv
    calc S*B⁻¹*S*(S*B*S) = S*(B⁻¹*(S*S)*B)*S := by simp only [Matrix.mul_assoc]
         _ = 1 := by rw [ss, mul_one, B.nonsing_inv_mul det, mul_one, ss]
  rw [eq, inv]; ext i j; simp only [Matrix.of_apply, S, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have pos : 0 ≤ B i j := by
    by_cases a : i = j <;> by_cases b : D.Adj i j <;> simp [B, biadjacency, a, b, ac.irrefl]
  cases a : c i <;> cases b : c j <;> simp [sign, pos, abs_of_nonneg]

/-- **Inverse adjacency in the original vertex labels.** For a bipartite graph with named
matching pairs, under acyclicity of its contracted digraph, the inverse entry from right
$i$ to left $j$ is the signed path sum from $i$ to $j$. No topological relabeling needs
to be computed to use the formula.

Sources:
- Yang and Ye, [Theorem 2.4, pp. 5–6](https://arxiv.org/pdf/1611.06535v1#page=5), give the
  unweighted alternating-path formula for vertices of the given graph. McLeman and McNicholas,
  [§2, Theorem 2.1, p. 3](https://arxiv.org/pdf/1108.3588v1#page=3) and
  [(1)–(2), p. 4](https://arxiv.org/pdf/1108.3588v1#page=4), for its block and contracted-path
  forms.
- Bapat and Ghorbani, [§2, Theorem 1, (1), pp. 2–3](https://arxiv.org/pdf/1303.2177v1#page=2)
  and [(4), p. 4](https://arxiv.org/pdf/1303.2177v1#page=4), for alternating paths of the
  triangular matrix and its bipartite block form. Transport along the specified matching-aligned
  labeling gives the displayed equality here. -/
public theorem inverse_at_matched_labels [Finite V] [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (label : V ⊕ V ≃ U)
    (left : ∀ i j, ¬G.Adj (label (.inl i)) (label (.inl j)))
    (right : ∀ i j, ¬G.Adj (label (.inr i)) (label (.inr j)))
    (diag : ∀ i, G.Adj (label (.inl i)) (label (.inr i)))
    (ac : (contract G label).IsAcyclic) (i j : V) :
    (G.adjMatrix ℤ)⁻¹ (label (.inr i)) (label (.inl j)) =
      pathMatrix (contract G label) (fun _ _ => (-1 : ℤ)) i j := by
  classical
  let := Fintype.ofFinite V
  let g := reconstruct G label left right diag
  have eq := g.reindex_adjMatrix (α := ℤ)
  have inv := congrArg (fun A : Matrix U U ℤ => A⁻¹) eq
  rw [Matrix.inv_reindex, adjacency_inverse _ ac] at inv
  have entry := congrArg (fun A : Matrix U U ℤ => A (g (.inr i)) (g (.inl j))) inv
  have h : (G.adjMatrix ℤ)⁻¹ (g (.inr i)) (g (.inl j)) =
      pathMatrix (contract G label) (fun _ _ => (-1 : ℤ)) i j := by
    simpa [Matrix.reindex_apply] using entry.symm
  exact h

end Digraph.MatchedPairs
