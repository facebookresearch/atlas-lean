/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Set.Finite.Basic

/-!
# Paths between two vertices of a finite digraph

For a digraph `G` on a finite vertex type and vertices `a`, `b`, `G.pathsBetween a b` is the
finite set of directed paths of `G` (`Digraph.paths`: duplicate-free vertex lists whose
consecutive vertices are joined by edges) with first vertex `a` and last vertex `b`. The path
graph `Digraph.pathGraph n` on `Fin (n + 1)` has the edges `i → i + 1`.

## Main results

* `Digraph.mem_pathsBetween`: for a digraph on a finite vertex type, a list lies in
  `G.pathsBetween a b` exactly when it is a chain of edges without repeated vertices, from `a`
  to `b`.
* `Digraph.pathsBetween_self`: for a digraph on a finite vertex type, the only path from a vertex
  to itself is the one-vertex list.
* `Digraph.reflTransGen_of_mem_pathsBetween`: for a digraph on a finite vertex type, every vertex
  of a path from `a` to `b` reaches `b` by a directed walk.
* `Digraph.pathGraph_isAcyclic`: the path graph has no directed cycle.

## References

* M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with
  applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866,
  General framework (the path sets `P_{1,N}`, the path graph of Fig 2) and Materials and methods
  (the path sets `P_{1,x}`), <https://doi.org/10.1371/journal.pcbi.1006866>.
-/

@[expose] public section

namespace Digraph

variable {V : Type*}

/-- **Paths between two vertices.** For a digraph `G` on a finite type and vertices `a`, `b`,
the finite set of duplicate-free vertex lists `p = (p₁, …, p_{l+1})` with `p₁ = a`,
`p_{l+1} = b` and an edge `p_i → p_{i+1}` of `G` for every `i ≤ l` (the lists of
`Digraph.paths` with first vertex `a` and last vertex `b`).

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path set `P_{1,N}`) and Materials and methods (the path sets `P_{1,x}`). -/
noncomputable def pathsBetween [Finite V] (G : Digraph V) (a b : V) : Finset (List V) :=
  (Digraph.finite_paths (G := G)).subset
    (t := {p | p ∈ G.paths ∧ p.head? = some a ∧ p.getLast? = some b}) (fun _ hp => hp.1)
    |>.toFinset

/-- **Path graph.** The digraph on `Fin (n + 1)` whose only edges are `i → i + 1`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path graph, Fig 2). -/
def pathGraph (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj i j := (j : ℕ) = i + 1

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun i j =>
  inferInstanceAs (Decidable ((j : ℕ) = i + 1))

/-- **Membership in a path set.** For a digraph `G` on a finite vertex type and vertices `a`,
`b`, a list `p` lies in `G.pathsBetween a b` exactly when consecutive vertices of `p` are joined
by edges of `G`, `p` has no repeated vertex, its first vertex is `a` and its last vertex is `b`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path set `P_{1,N}`). -/
theorem mem_pathsBetween [Finite V] {G : Digraph V} {a b : V} {p : List V} :
    p ∈ G.pathsBetween a b ↔
      p.IsChain G.Adj ∧ p.Nodup ∧ p.head? = some a ∧ p.getLast? = some b := by
  rw [pathsBetween, Set.Finite.mem_toFinset]
  simp [Digraph.paths, and_assoc]

/-- **Paths from a vertex to itself.** For every digraph `G` on a finite type and every vertex
`a`, the only path from `a` to `a` is the one-vertex list `[a]`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (paths have distinct vertices). -/
theorem pathsBetween_self [Finite V] (G : Digraph V) (a : V) : G.pathsBetween a a = {[a]} := by
  ext p
  rw [mem_pathsBetween, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hnd, hh, hl⟩
    rcases p with _ | ⟨c, q⟩
    · simp at hh
    · have hc : c = a := by simpa using hh
      subst hc
      rcases q with _ | ⟨d, q'⟩
      · rfl
      · exfalso
        rw [List.getLast?_cons_cons] at hl
        exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? hl)
  · rintro rfl
    exact ⟨List.isChain_singleton a, List.nodup_singleton a, rfl, by simp⟩

private theorem reflTransGen_of_mem_of_getLast? {R : V → V → Prop} :
    ∀ {l : List V} {x y : V}, l.IsChain R → y ∈ l → l.getLast? = some x →
      Relation.ReflTransGen R y x
  | [], _, _, _, hy, _ => by simp at hy
  | [c], x, y, _, hy, hl => by
      simp only [List.mem_singleton] at hy
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      rw [hy, hl]
  | c :: d :: l, x, y, hch, hy, hl => by
      rw [List.isChain_cons_cons] at hch
      rw [List.getLast?_cons_cons] at hl
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Relation.ReflTransGen.head hch.1
          (reflTransGen_of_mem_of_getLast? hch.2 (by simp) hl)
      · exact reflTransGen_of_mem_of_getLast? hch.2 hy hl

/-- **Vertices of a path reach its end.** For a digraph `G` on a finite vertex type, a path `p`
from `a` to `b` and a vertex `y` of `p`, there is a directed walk of `G` from `y` to `b`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (paths in the type graph). -/
theorem reflTransGen_of_mem_pathsBetween [Finite V] {G : Digraph V} {a b y : V} {p : List V}
    (hp : p ∈ G.pathsBetween a b) (hy : y ∈ p) : Relation.ReflTransGen G.Adj y b := by
  obtain ⟨hch, -, -, hl⟩ := mem_pathsBetween.mp hp
  exact reflTransGen_of_mem_of_getLast? hch hy hl

/-- **The path graph is acyclic.** For every `n`, the path graph on `Fin (n + 1)`, with edges
`i → i + 1`, has no directed cycle.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path graph, Fig 2, in the acyclic setting). -/
theorem pathGraph_isAcyclic (n : ℕ) : (pathGraph n).IsAcyclic := by
  have key : ∀ a b, Relation.TransGen (pathGraph n).Adj a b → (a : ℕ) < b := by
    intro a b h
    induction h with
    | single hab => simp only [pathGraph] at hab; omega
    | tail _ hbc ih => simp only [pathGraph] at hbc; omega
  exact fun v hv => lt_irrefl _ (key v v hv)

end Digraph
