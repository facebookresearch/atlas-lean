/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Medians of a finite tree

A median minimizes the sum of distances from a single vertex. Its branches are the actual
components after deleting that vertex. Moving across an edge changes the distance sum by the
number of vertices left behind minus the number of vertices in the branch entered.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- **Sum of distances from one vertex.** Sum the graph distance from a vertex to every
vertex of the finite graph, including its zero distance to itself. On a connected graph
minimizing this quantity is equivalent to minimizing the average vertex distance.

Source: Durant and Wagner, [§1, pp. 1–2](https://arxiv.org/pdf/1802.09334v3#page=1),
for the distance objective defining a centroid, as distinct from the maximum-distance center. -/
noncomputable def vertexDistanceSum [Fintype V] (T : SimpleGraph V) (v : V) : ℕ :=
  ∑ x : V, T.dist v x

/-- **The vertices in a branch at a deleted vertex.** Take one connected component of
the subgraph induced by the complement of `{v}`, and regard its vertices as a finite set
of original vertices. The removed vertex is never counted.

Source: Durant and Wagner, [§1, pp. 1–2](https://arxiv.org/pdf/1802.09334v3#page=2),
for the branches at a vertex in the tree median criterion. -/
noncomputable def medianBranch [Fintype V] (T : SimpleGraph V) (v : V)
    (C : (T.induce {v}ᶜ).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ hx : x ≠ v, (T.induce {v}ᶜ).connectedComponentMk ⟨x, hx⟩ = C

private theorem mem_branch [Fintype V] {v x : V} {C : (T.induce {v}ᶜ).ConnectedComponent} :
    x ∈ T.medianBranch v C ↔ ∃ hx : x ≠ v, (T.induce {v}ᶜ).connectedComponentMk ⟨x, hx⟩ = C := by
  classical simp [medianBranch]

/-- **The branch size is the cardinality of the vertex-deletion component.** Counting
original vertices in the branch agrees with counting vertices of Mathlib’s component
support in the induced graph. Neither count includes the deleted vertex.

Source: Durant and Wagner, [§1, p. 2](https://arxiv.org/pdf/1802.09334v3#page=2),
for branch sizes; this identifies the two representations. -/
theorem card_medianBranch [Fintype V] (T : SimpleGraph V) (v : V)
    (C : (T.induce {v}ᶜ).ConnectedComponent) : (T.medianBranch v C).card = C.supp.ncard := by
  classical
  let incl := Function.Embedding.subtype (fun x : V => x ∈ ({v}ᶜ : Set V))
  have eq : T.medianBranch v C = C.supp.toFinset.map incl := by
    ext x; rw [mem_branch, Finset.mem_map]; constructor
    · rintro ⟨hx, hc⟩; exact ⟨⟨x, hx⟩, Set.mem_toFinset.mpr ((C.mem_supp_iff _).mpr hc), rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, (C.mem_supp_iff y).mp (Set.mem_toFinset.mp hy)⟩
  rw [eq, Finset.card_map, Set.ncard_eq_toFinset_card']

private theorem path_length {x y : V} (ht : T.IsTree) {p : T.Walk x y} (hp : p.IsPath) :
    p.length = T.dist x y := by
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist x y
  have eq := (ht.existsUnique_path x y).unique hp (q.isPath_of_length_eq_dist hq)
  exact eq ▸ hq

private theorem dist_via {x y v : V} (ht : T.IsTree) {p : T.Walk x y} (hp : p.IsPath)
    (hv : v ∈ p.support) : T.dist x y = T.dist x v + T.dist v y := by
  classical
  rw [← path_length ht hp, ← path_length ht (hp.takeUntil hv), ← path_length ht (hp.dropUntil hv)]
  simpa only [Walk.length_append] using (congrArg Walk.length (p.take_spec hv)).symm

-- If x is outside y's branch, every y–x path must contain the deleted vertex.
private theorem dist_outside [Fintype V] {v y x : V} (ht : T.IsTree) (hy : y ≠ v)
    (outside : x ∉ T.medianBranch v ((T.induce {v}ᶜ).connectedComponentMk ⟨y, hy⟩)) :
    T.dist y x = T.dist y v + T.dist v x := by
  classical
  obtain ⟨p, hp⟩ := ht.connected.exists_isPath y x
  apply dist_via ht hp
  by_contra avoid
  have stays (z) (hz : z ∈ p.support) : z ∈ ({v}ᶜ : Set V) := fun e => avoid (e ▸ hz)
  have hx : x ≠ v := stays x p.end_mem_support
  exact outside (mem_branch.mpr ⟨hx, ConnectedComponent.sound (p.induce _ stays).reachable.symm⟩)

-- For an adjacent y inside its own branch, prepend the edge v–y to a simple branch path.
private theorem dist_inside [Fintype V] {v y x : V} (ht : T.IsTree) (adj : T.Adj v y)
    (inside : x ∈ T.medianBranch v ((T.induce {v}ᶜ).connectedComponentMk ⟨y, adj.ne.symm⟩)) :
    T.dist v x = T.dist y x + 1 := by
  classical
  obtain ⟨hx, eq⟩ := mem_branch.mp inside
  obtain ⟨p, hp⟩ := (ConnectedComponent.exact eq.symm).exists_isPath
  let emb := Embedding.induce (G := T) ({v}ᶜ : Set V)
  let q := p.map emb.toHom
  have hq : q.IsPath := hp.map emb.injective
  have avoid : v ∉ q.support := by
    simp only [q, Walk.support_map, List.mem_map]
    rintro ⟨z, _, e⟩; exact z.property e
  have hc : (q.cons adj).IsPath := hq.cons avoid
  exact (path_length ht hc).symm.trans (congrArg (· + 1) (path_length ht hq))

-- Each nonempty component contains a neighbor of v: take the first step on a simple
-- path from v to any representative of that component. Its tail avoids v.
private theorem neighbor_in_branch {v : V} (ht : T.IsTree)
    (C : (T.induce {v}ᶜ).ConnectedComponent) :
    ∃ b, ∃ h : T.Adj v b, (T.induce {v}ᶜ).connectedComponentMk ⟨b, h.ne.symm⟩ = C := by
  classical
  induction C using ConnectedComponent.ind with
  | _ x =>
    obtain ⟨x, hx⟩ := x
    obtain ⟨p, hp⟩ := ht.connected.exists_isPath v x
    cases p with
    | nil => exact (hx rfl).elim
    | cons adj tail =>
      have av := (Walk.cons_isPath_iff _ _).mp hp |>.2
      have stays (z) (hz : z ∈ tail.support) : z ∈ ({v}ᶜ : Set V) := fun e => av (e ▸ hz)
      exact ⟨_, adj, ConnectedComponent.sound (tail.induce _ stays).reachable⟩

private theorem sum_bonus [Fintype V] [DecidableEq V] (B : Finset V) (k : ℕ) :
    (∑ x : V, if x ∈ B then k else 0) = B.card * k := by
  rw [← Finset.sum_filter]; simp

/-- **Change in distance sum across a tree edge.** Move from `v` to its neighbor `b`.
If the branch at `v` containing `b` has `s` vertices, the new distance sum plus `2s`
equals the old distance sum plus the total vertex count. Thus a move into a strictly
larger-than-half branch improves the objective; a half-size branch gives a tie.

Source: Wang and Zhang, [§4, Theorem 4.1, p. 8](https://arxiv.org/pdf/2302.02311v1#page=8),
for the adjacent-vertex difference specialized to ordinary distance (`k = 2`). The
addition-only identity here avoids truncated natural subtraction. -/
theorem IsTree.vertexDistanceSum_reroot [Fintype V] {v b : V} (ht : T.IsTree) (h : T.Adj v b) :
    let B := T.medianBranch v ((T.induce {v}ᶜ).connectedComponentMk ⟨b, h.ne.symm⟩)
    T.vertexDistanceSum b + 2 * B.card = T.vertexDistanceSum v + Fintype.card V := by
  classical
  intro B
  have step (x : V) : T.dist b x + (if x ∈ B then 2 else 0) = T.dist v x + 1 := by
    by_cases hx : x ∈ B
    · have := dist_inside ht h hx; simp only [hx, ite_true]; omega
    · have eq := dist_outside ht h.ne.symm hx
      rw [dist_eq_one_iff_adj.mpr h.symm] at eq
      simp [hx, eq, Nat.add_comm]
  have sums := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => step x)
  simp only [Finset.sum_add_distrib, sum_bonus, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.mul_one, Nat.mul_comm B.card 2] at sums
  exact sums

/-- **Tree median criterion by vertex-deletion components.** A vertex minimizes the sum of
its distances to all vertices if and only if each component after deleting it has at most
half the tree's vertices. Doubling the component size gives the condition without rounding.
The criterion also applies to a singleton, whose deletion leaves no components.

Source: Durant and Wagner, [§1, pp. 1–2](https://arxiv.org/pdf/1802.09334v3#page=2),
for the equivalence between minimizing mean distance and the half-branch condition. -/
theorem IsTree.isMedian_iff_branches [Fintype V] (ht : T.IsTree) (v : V) :
    (∀ y, T.vertexDistanceSum v ≤ T.vertexDistanceSum y) ↔
      ∀ C : (T.induce {v}ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Fintype.card V := by
  classical
  constructor
  · intro best C
    rw [← card_medianBranch T v C]
    obtain ⟨b, h, eq⟩ := neighbor_in_branch ht C
    have change := ht.vertexDistanceSum_reroot h
    dsimp only at change
    rw [eq] at change
    have := best b; omega
  · intro half y
    by_cases eq : y = v
    · rw [eq]
    let C := (T.induce {v}ᶜ).connectedComponentMk ⟨y, eq⟩
    let B := T.medianBranch v C
    let d := T.dist y v
    have step (x : V) : T.dist v x + d ≤ T.dist y x + (if x ∈ B then 2 * d else 0) := by
      by_cases hx : x ∈ B
      · have tri : T.dist v x ≤ d + T.dist y x := by
          rw [show d = T.dist v y from dist_comm]; exact ht.connected.dist_triangle
        simp [hx]; omega
      · have e := dist_outside ht eq hx
        change T.dist y x = d + T.dist v x at e
        simp [hx, e, Nat.add_comm]
    have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => step x)
    have halfC := half C
    rw [← card_medianBranch T v C] at halfC
    have bound := Nat.mul_le_mul_right d halfC
    change (2 * B.card) * d ≤ _ at bound
    rw [show 2 * B.card * d = B.card * (2 * d) by ac_rfl] at bound
    simp only [Finset.sum_add_distrib, sum_bonus, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at total
    change T.vertexDistanceSum v + Fintype.card V * d ≤
      T.vertexDistanceSum y + B.card * (2 * d) at total
    omega

/-- **Testing neighbors suffices for a tree median.** A vertex of a finite tree minimizes
total distance globally exactly when no adjacent vertex has smaller total distance.
In particular, failure of the branch-size criterion gives a strictly improving edge.

Source: Durant and Wagner, [§1, pp. 1–2](https://arxiv.org/pdf/1802.09334v3#page=2),
for the median criterion; the neighbor test follows from the distance change across an edge. -/
theorem IsTree.isMedian_iff_neighbors [Fintype V] (ht : T.IsTree) (v : V) :
    (∀ y, T.vertexDistanceSum v ≤ T.vertexDistanceSum y) ↔
      ∀ b, T.Adj v b → T.vertexDistanceSum v ≤ T.vertexDistanceSum b := by
  refine ⟨fun best b _ => best b, fun localMin => (ht.isMedian_iff_branches v).mpr ?_⟩
  intro C
  rw [← card_medianBranch T v C]
  obtain ⟨b, h, eq⟩ := neighbor_in_branch ht C
  have change := ht.vertexDistanceSum_reroot h
  dsimp only at change
  rw [eq] at change
  have := localMin b h; omega

/-- **Adjacent medians tie precisely on a half-size branch.** Starting at a median of a
finite tree and crossing an edge preserves global optimality exactly when the branch
entered contains half of all vertices.

Source: Durant and Wagner, [§1, p. 2](https://arxiv.org/pdf/1802.09334v3#page=2),
for adjacent centroids at a half-size split. -/
theorem IsTree.adjacent_median_iff_half [Fintype V] (ht : T.IsTree) {v b : V} (h : T.Adj v b)
    (best : ∀ y, T.vertexDistanceSum v ≤ T.vertexDistanceSum y) :
    (∀ y, T.vertexDistanceSum b ≤ T.vertexDistanceSum y) ↔
      2 * (T.medianBranch v ((T.induce {v}ᶜ).connectedComponentMk ⟨b, h.ne.symm⟩)).card =
        Fintype.card V := by
  have step := ht.vertexDistanceSum_reroot h
  dsimp only at step
  constructor
  · intro other
    have eq := le_antisymm (best b) (other v); omega
  · intro half y; have := best y; omega

/-- **A finite tree has a vertex with no branch larger than half the tree.** Such a vertex
can be obtained by minimizing the distance sum on the finite, nonempty vertex set.

Source: Durant and Wagner, [§1, pp. 1–2](https://arxiv.org/pdf/1802.09334v3#page=2),
for centroids of trees and their characterization by branch sizes. -/
theorem IsTree.exists_median_balanced [Fintype V] (ht : T.IsTree) :
    ∃ v : V, (∀ y, T.vertexDistanceSum v ≤ T.vertexDistanceSum y) ∧
      ∀ C : (T.induce {v}ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Fintype.card V := by
  let _ := ht.connected.nonempty
  obtain ⟨v, _, best⟩ :=
    Finset.exists_min_image Finset.univ T.vertexDistanceSum Finset.univ_nonempty
  have h (y : V) := best y (Finset.mem_univ _)
  exact ⟨v, h, (ht.isMedian_iff_branches v).mp h⟩

end SimpleGraph
