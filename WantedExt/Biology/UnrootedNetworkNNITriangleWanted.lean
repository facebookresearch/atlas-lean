/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.CubicGenerator
public import Domains.Biology.Phylogenetics.UnrootedNetworkNNITriangle

/-! # Connectivity within and between tiers of the unrooted network space -/

@[expose] public section

namespace Phylogenetics.UnrootedNetwork

/-- Any two unrooted binary networks of cycle rank zero (trees) on the same set of at least
three taxa are joined, up to leaf-label-preserving isomorphism, by a finite NNI path.

Sources: D. F. Robinson, *Comparison of labeled trees with valency three*, J. Combin. Theory
Ser. B 11 (1971), 105–119; Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, base case. -/
public theorem_wanted tree_nni_connected (X : Type) : 3 ≤ Nat.card X →
    ∀ A B : Phylogenetics.UnrootedNetwork X, A.reticulation = 0 → B.reticulation = 0 →
      Relation.ReflTransGen NNI A.shape B.shape

/-- From every positive-cycle-rank unrooted binary network on at least three taxa, an NNI path
reaches a triangle expansion of an unlabelled vertex of another network on the same leaf set.
Equivalently the endpoint has an isolated triangle whose contraction is the smaller network.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, Observation 1; Theorem 1,
Figures 5 and 6. -/
public theorem_wanted nni_exposes_triangle (X : Type) : 3 ≤ Nat.card X →
    ∀ A : Phylogenetics.UnrootedNetwork X, 0 < A.reticulation →
      ∃ (P : Phylogenetics.UnrootedNetwork X) (v : P.Vertex) (hv : v ∉ Set.range P.leaf),
        Relation.ReflTransGen NNI A.shape (P.expand v hv).shape

/-- On a set of at least three taxa, any two one-step triangle expansions of the same unrooted
network shape are joined by finitely many NNIs (the expanded vertices need not be the same).

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, Observation 2 and Figure 10. -/
public theorem_wanted triangle_slide (X : Type) : 3 ≤ Nat.card X →
    ∀ a u v : Shape X, Triangle a u → Triangle a v → Relation.ReflTransGen NNI u v

/-- On a set of at least three taxa, if `u` is a triangle expansion of `a` and one NNI takes
`a` to `b`, some triangle expansion `v` of `b` is joined to `u` by finitely many NNIs.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, Observation 3 and Figure 11. -/
public theorem_wanted triangle_lift_nni (X : Type) : 3 ≤ Nat.card X →
    ∀ a b u : Shape X, Triangle a u → NNI a b →
      ∃ v, Triangle b v ∧ Relation.ReflTransGen NNI u v

/-- On a taxon set `X` of at least three elements, any two finite connected unrooted binary
networks with the same number of vertices are joined, up to leaf-label-preserving isomorphism,
by finitely many NNIs alone. For fixed `X`, equal vertex count is equivalent to equal
reticulation number. The induction uses tree connectivity and three local triangle results.

Sources: K. T. Huber, V. Moulton and T. Wu, *Transforming phylogenetic networks: Moving beyond
tree space*, J. Theor. Biol. 404 (2016), 30–39, doi:10.1016/j.jtbi.2016.05.030;
arXiv:1601.01788, Theorem 3. -/
public theorem_wanted nni_connected (X : Type) (hX : 3 ≤ Nat.card X) :
    ∀ A B : Phylogenetics.UnrootedNetwork X, Nat.card A.Vertex = Nat.card B.Vertex →
      Relation.ReflTransGen NNI A.shape B.shape :=
  nni_connected_of_triangle_reductions (❰tree_nni_connected❱ X hX) (❰nni_exposes_triangle❱ X hX)
    (❰triangle_slide❱ X hX) (❰triangle_lift_nni❱ X hX)

/-- On a taxon set `X` of at least three elements, any two finite connected unrooted binary
networks, without restriction on reticulation number, are joined up to leaf-label-preserving
isomorphism by finitely many NNIs and triangle expansions or contractions.

Sources: K. T. Huber, V. Moulton and T. Wu, *Transforming phylogenetic networks: Moving beyond
tree space*, J. Theor. Biol. 404 (2016), 30–39, doi:10.1016/j.jtbi.2016.05.030;
arXiv:1601.01788, Theorem 4. -/
public theorem_wanted nni_triangle_connected (X : Type) (hX : 3 ≤ Nat.card X)
    (A B : Phylogenetics.UnrootedNetwork X) : Relation.ReflTransGen Move A.shape B.shape :=
  moves_connected_of_nni_connected hX (❰nni_connected❱ X hX) A B

open WantedExt.Biology.NNIDiameterWanted

/-- A finite simple graph containing a labelled copy of a set `X` of at least three taxa is a
network on `X` (connected, labelled vertices of degree one, all other vertices of degree three)
if and only if it is isomorphic, preserving all labels, to a network reachable from some
phylogenetic tree on `X` using only NNIs and positive triangle expansions. The graph at the
endpoint is not assumed to be a network on the left.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 1. -/
public theorem_wanted network_iff_constructed_from_tree (X V : Type) [Finite V]
    (hX : 3 ≤ Nat.card X) (G : SimpleGraph V) (l : X ↪ V) :
    (G.Connected ∧ (∀ x, Nat.card (G.neighborSet (l x)) = 1) ∧
      ∀ v, v ∉ Set.range l → Nat.card (G.neighborSet v) = 3) ↔
    ∃ T N : Phylogenetics.UnrootedNetwork X, T.graph.IsTree ∧
      (∃ f : G ≃g N.graph, ∀ x, f (l x) = N.leaf x) ∧
      Relation.ReflTransGen (fun a b => NNI a b ∨ Triangle a b) T.shape N.shape := by
  constructor
  · rintro ⟨hc, hl, hi⟩
    let N : Phylogenetics.UnrootedNetwork X := ⟨V, G, hc, l, hl, hi⟩
    obtain ⟨T, ht, path⟩ := exists_tree_positive_path_of_exposure (❰nni_exposes_triangle❱ X hX) N
    exact ⟨T, N, ht, ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩, path⟩
  · rintro ⟨_, N, _, ⟨f, hf⟩, _⟩
    refine ⟨f.connected_iff.mpr N.connected, fun x => ?_, fun v hv => ?_⟩
    · exact (Nat.card_congr (f.mapNeighborSet (l x))).trans (by rw [hf x, N.leaf_degree])
    · refine (Nat.card_congr (f.mapNeighborSet v)).trans (N.internal_degree _ ?_)
      rintro ⟨x, hx⟩
      exact hv ⟨x, f.injective ((hf x).trans hx)⟩

open EndpointMapMultigraph in
/-- For `k ≥ 2`, a finite multigraph is a level-`k` generator (connected, loopless, bridgeless
and cubic with `2(k-1)` vertices) if and only if it is obtained from the two-vertex triple-edge
theta graph in exactly `k-2` H or L expansions. H can use incident or parallel distinct edges;
L subdivides one edge twice and doubles the middle edge. Graphs are compared up to relabelling.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §2, Theorem 2, Figure 8 and Appendix A. -/
public theorem_wanted generator_iff_theta_expansions (G : FiniteMultigraph) (k : ℕ) : 2 ≤ k →
    (G.IsBridgelessCubic ∧ Fintype.card G.Vertex = 2 * (k - 1)) ↔
    ∃ seq : Fin (k - 2 + 1) → FiniteMultigraph, (seq 0).IsTheta ∧ seq (Fin.last (k - 2)) = G ∧
      ∀ j : Fin (k - 2), (seq j.castSucc).IsHLExpansion (seq j.succ)

/-- On networks with the same finite leaf set of at least three taxa, the least number of NNIs
and triangle operations is a metric. The distance is the minimum of the lengths of walks in
the whole-network move graph, not a distance that counts changes of internal vertex names.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5, Theorem 5. -/
public theorem_wanted network_shortest_path_metric (X : Type) (hX : 3 ≤ Nat.card X) :
    ∃ m : MetricSpace (Shape X), ∀ a b, m.dist a b = ((networkGraph X).dist a b : ℝ) ∧
      IsLeast {n : ℕ | ∃ p : (networkGraph X).Walk a b, p.length = n} ((networkGraph X).dist a b) :=
  (networkGraph X).exists_shortestWalkMetric
    (networkGraph_preconnected_of_moves (❰nni_triangle_connected❱ X hX))

/-- For each tier `i ≥ 0` on a fixed finite set `X` of at least three taxa, the least number
of NNIs is a metric on the networks with `2 (|X| + i - 1)` vertices. The minimum is taken
over walks entirely in that tier, with no triangle operations.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5, Theorem 5. -/
public theorem_wanted tier_shortest_path_metric (X : Type) [Fintype X] (hX : 3 ≤ Nat.card X)
    (i : ℕ) : ∃ m : MetricSpace (tier X i), ∀ a b, m.dist a b = ((tierGraph X i).dist a b : ℝ) ∧
      IsLeast {n : ℕ | ∃ p : (tierGraph X i).Walk a b, p.length = n} ((tierGraph X i).dist a b) :=
  (tierGraph X i).exists_shortestWalkMetric (tierGraph_preconnected_of_nni (❰nni_connected❱ X hX) i)

end Phylogenetics.UnrootedNetwork
