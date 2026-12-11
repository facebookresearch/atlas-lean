/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Multiset.Filter

/-!
# Loop deletion in the reduction of edgebased graphs

We record a finite undirected multigraph by its set of vertex labels and its multiset of
unordered pairs of labels. Thus parallel copies are indistinguishable but are counted, a loop
has two equal ends, and deleting an edge does not implicitly delete its vertices. A successful
reduction is described backwards, starting from a single edge, so its input is necessarily
connected and has at least two vertices. Subdivision may replace a loop by two parallel edges.

The proof of the three-operation characterization erases loops throughout a four-operation
reduction. When this erases the edge being subdivided, the subdivision is simulated backwards
by attaching a leaf and doubling its edge.
-/

@[expose] public section

namespace Phylogenetics

variable {α : Type*} [DecidableEq α]

/-- A finite graph with vertex set `V` and edge multiset `E` reduces to a single non-loop edge by
leaf deletion, degree-two suppression, and parallel-copy deletion; single-loop deletion is also
permitted exactly when `allowLoops` is true. The constructors record the reductions backwards:
a leaf or subdivision vertex is fresh, all existing endpoints are retained, and the final two
vertices are never removed. A successful witness in particular forces all endpoints into `V`.
Sources: Fischer, Galla, Herbst, Long and Wicke, *Classes of treebased networks*,
arXiv:1810.06844v4, §2.1 (restriction operations 1–4) and §3.1 (Algorithm 1). -/
inductive ReducesToEdge (allowLoops : Bool) : Finset α → Multiset (Sym2 α) → Prop where
  /-- A single edge on two distinct vertices is the stopping graph.
  Sources: Fischer et al., *Classes of treebased networks*, §3.1, Algorithm 1. -/
  | edge {x y : α} (hxy : x ≠ y) : ReducesToEdge allowLoops {x, y} (s(x, y) ::ₘ 0)
  /-- Attach a fresh leaf `z` to a vertex `x` of a graph that reduces to an edge.
  Sources: Fischer et al., *Classes of treebased networks*, §2.1, operation 1. -/
  | leaf {V E} {x z : α} (hx : x ∈ V) (hz : z ∉ V) (h : ReducesToEdge allowLoops V E) :
      ReducesToEdge allowLoops (insert z V) (s(x, z) ::ₘ E)
  /-- Subdivide one edge with endpoints `x,y` in the vertex set of a graph that reduces to an
  edge, using a fresh vertex `z`. When `x = y` the two new edges are parallel.
  Sources: Fischer et al., *Classes of treebased networks*, §2.1, operation 2 and §3.2.1, Fig. 7. -/
  | series {V E} {x y z : α} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∉ V)
      (h : ReducesToEdge allowLoops V (s(x, y) ::ₘ E)) :
      ReducesToEdge allowLoops (insert z V) (s(x, z) ::ₘ s(y, z) ::ₘ E)
  /-- Duplicate an edge of a graph that reduces to an edge, keeping its vertices unchanged.
  Sources: Fischer et al., *Classes of treebased networks*, §2.1, operation 3. -/
  | parallel {V E} {e : Sym2 α} (h : ReducesToEdge allowLoops V (e ::ₘ E)) :
      ReducesToEdge allowLoops V (e ::ₘ e ::ₘ E)
  /-- When single-loop deletion is permitted, add a loop at a vertex of a graph reducing to an edge.
  Sources: Fischer et al., *Classes of treebased networks*, §2.1, operation 4. -/
  | loop {V E} {x : α} (enabled : allowLoops = true) (hx : x ∈ V)
      (h : ReducesToEdge allowLoops V E) : ReducesToEdge allowLoops V (s(x, x) ::ₘ E)

variable {V : Finset α} {E : Multiset (Sym2 α)}

private theorem allowLoops {b : Bool} (h : ReducesToEdge b V E) : ReducesToEdge true V E := by
  induction h with
  | edge hxy => exact .edge hxy
  | leaf hx hz _ ih => exact .leaf hx hz ih
  | series hx hy hz _ ih => exact .series hx hy hz ih
  | parallel _ ih => exact .parallel ih
  | loop _ hx _ ih => exact .loop rfl hx ih

omit [DecidableEq α] in
private theorem neOfFresh {V : Finset α} {x z : α} (hx : x ∈ V) (hz : z ∉ V) : x ≠ z :=
  fun heq ↦ hz (heq ▸ hx)

private theorem keepPair {x y : α} (h : x ≠ y) (E : Multiset (Sym2 α)) :
    (s(x, y) ::ₘ E).filter (fun e ↦ ¬e.IsDiag) = s(x, y) ::ₘ E.filter (fun e ↦ ¬e.IsDiag) :=
  Multiset.filter_cons_of_pos _ h

private theorem dropLoop (x : α) (E : Multiset (Sym2 α)) :
    (s(x, x) ::ₘ E).filter (fun e ↦ ¬e.IsDiag) = E.filter (fun e ↦ ¬e.IsDiag) :=
  Multiset.filter_cons_of_neg _ (fun h ↦ h rfl)

/-- If a finite multigraph reduces to one edge using leaf deletion, degree-two suppression,
parallel-copy deletion and loop deletion, deleting all its loops at the outset leaves a graph
reducible to one edge using only the first three operations, on the same vertex set.
Sources: derived from the loop-elimination argument in Fischer et al., *Classes of treebased
networks*, arXiv:1810.06844v4, §3.2.1, proof of Theorem 1 and Fig. 7. -/
theorem ReducesToEdge.eraseLoops (h : ReducesToEdge true V E) :
    ReducesToEdge false V (E.filter fun e ↦ ¬e.IsDiag) := by
  induction h with
  | edge hxy =>
    rw [keepPair hxy, Multiset.filter_zero]
    exact .edge hxy
  | leaf hx hz _ ih =>
    rw [keepPair (neOfFresh hx hz)]
    exact .leaf hx hz ih
  | @series V E x y z hx hy hz _ ih =>
    rw [keepPair (neOfFresh hx hz), keepPair (neOfFresh hy hz)]
    by_cases heq : x = y
    · subst y
      rw [dropLoop] at ih
      exact .parallel (.leaf hx hz ih)
    · rw [keepPair heq] at ih
      exact .series hx hy hz ih
  | @parallel V E e _ ih =>
    by_cases hd : e.IsDiag
    · simpa only [Multiset.filter_cons_of_neg (p := fun f : Sym2 α ↦ ¬f.IsDiag) _
        (not_not_intro hd)] using ih
    · simp only [Multiset.filter_cons_of_pos (p := fun f : Sym2 α ↦ ¬f.IsDiag) _ hd] at ih ⊢
      exact .parallel ih
  | loop _ _ _ ih =>
    rw [dropLoop]
    exact ih

/-- A finite generalized series-parallel graph is loopless and reduces to a single edge by leaf
deletion, degree-two suppression and parallel-copy deletion. Connectivity and at least two
vertices follow from the reduction to a single edge.
Sources: Fischer et al., *Classes of treebased networks*, arXiv:1810.06844v4, §2.1, p. 5. -/
def IsGeneralizedSeriesParallel (V : Finset α) (E : Multiset (Sym2 α)) : Prop :=
  (∀ e ∈ E, ¬e.IsDiag) ∧ ReducesToEdge false V E

/-- A finite multigraph is generalized series-parallel if and only if it is loopless and reduces
to a single edge by all four restriction operations. The successful reductions on both sides
force connectivity and at least two vertices; the starting graph need not have any leaves.
Sources: Fischer et al., *Classes of treebased networks*, arXiv:1810.06844v4, §3.2.1, Theorem 1. -/
theorem isGeneralizedSeriesParallel_iff :
    IsGeneralizedSeriesParallel V E ↔ (∀ e ∈ E, ¬e.IsDiag) ∧ ReducesToEdge true V E := by
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨hl, allowLoops hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨hl, (Multiset.filter_eq_self.mpr hl) ▸ hr.eraseLoops⟩

/-- A finite graph has at least two leaves when its vertex set contains two distinct labels of
degree one. Incidence is counted with multiplicity: each incident copy counts once and each
loop at the vertex contributes one more to account for its second end.
Sources: Fischer et al., *Classes of treebased networks*, arXiv:1810.06844v4, §§2.1 and 3.1. -/
def HasTwoLeaves (V : Finset α) (E : Multiset (Sym2 α)) : Prop :=
  let degree (x : α) := (E.filter fun e ↦ x ∈ e).card + E.count s(x, x)
  ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ degree x = 1 ∧ degree y = 1

/-- In the original two-leaf convention a finite graph is edgebased when it has two distinct
leaves and some execution of leaf shrinking reaches a single non-loop edge. This requires a
connected graph with at least two vertices, properties already forced by a successful reduction.
On a proper unrooted phylogenetic network the leaves are the labelled taxa.
Sources: Fischer et al., *Classes of treebased networks*, arXiv:1810.06844v4, §3.1, Definition 3. -/
def IsEdgebased (V : Finset α) (E : Multiset (Sym2 α)) : Prop :=
  HasTwoLeaves V E ∧ ReducesToEdge true V E

/-- For a finite graph with at least two distinct degree-one vertices, generalized series-parallel
is equivalent to loopless and edgebased in the two-leaf convention. Both sides require the graph
to reduce to a single edge and hence imply connectivity.
Sources: Fischer et al., *Classes of treebased networks*, arXiv:1810.06844v4, §3.2.1, Corollary 1,
on the domain of §3.1, Definition 3. -/
theorem isGeneralizedSeriesParallel_iff_loopless_edgebased (hleaves : HasTwoLeaves V E) :
    IsGeneralizedSeriesParallel V E ↔ (∀ e ∈ E, ¬e.IsDiag) ∧ IsEdgebased V E := by
  rw [isGeneralizedSeriesParallel_iff]
  exact ⟨fun ⟨hl, hr⟩ ↦ ⟨hl, hleaves, hr⟩, fun ⟨hl, _, hr⟩ ↦ ⟨hl, hr⟩⟩

end Phylogenetics
