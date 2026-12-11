/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.UnrootedNetworkNNITriangle

/-! # Connectivity within and between tiers of the unrooted network space -/

@[expose] public section

namespace Phylogenetics.UnrootedNetwork

/-- Any two unrooted binary networks of cycle rank zero (trees) on the same set of at least
three taxa are joined, up to leaf-label-preserving isomorphism, by a finite NNI path.

Sources: D. F. Robinson, *Comparison of labeled trees with valency three*, J. Combin. Theory
Ser. B 11 (1971), 105–119; Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, base case. -/
public theorem_wanted tree_nni_connected (X : Type*) : 3 ≤ Nat.card X →
    ∀ A B : Phylogenetics.UnrootedNetwork X, A.reticulation = 0 → B.reticulation = 0 →
      Relation.ReflTransGen NNI A.shape B.shape

/-- From every positive-cycle-rank unrooted binary network on at least three taxa, an NNI path
reaches a triangle expansion of an unlabelled vertex of another network on the same leaf set.
Equivalently the endpoint has an isolated triangle whose contraction is the smaller network.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, Observation 1; Theorem 1,
Figures 5 and 6. -/
public theorem_wanted nni_exposes_triangle (X : Type*) : 3 ≤ Nat.card X →
    ∀ A : Phylogenetics.UnrootedNetwork X, 0 < A.reticulation →
      ∃ (P : Phylogenetics.UnrootedNetwork X) (v : P.Vertex) (hv : v ∉ Set.range P.leaf),
        Relation.ReflTransGen NNI A.shape (P.expand v hv).shape

/-- On a set of at least three taxa, any two one-step triangle expansions of the same unrooted
network shape are joined by finitely many NNIs (the expanded vertices need not be the same).

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, Observation 2 and Figure 10. -/
public theorem_wanted triangle_slide (X : Type*) : 3 ≤ Nat.card X →
    ∀ a u v : Shape X, Triangle a u → Triangle a v → Relation.ReflTransGen NNI u v

/-- On a set of at least three taxa, if `u` is a triangle expansion of `a` and one NNI takes
`a` to `b`, some triangle expansion `v` of `b` is joined to `u` by finitely many NNIs.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Theorem 3, Observation 3 and Figure 11. -/
public theorem_wanted triangle_lift_nni (X : Type*) : 3 ≤ Nat.card X →
    ∀ a b u : Shape X, Triangle a u → NNI a b →
      ∃ v, Triangle b v ∧ Relation.ReflTransGen NNI u v

/-- On a taxon set `X` of at least three elements, any two finite connected unrooted binary
networks with the same number of vertices are joined, up to leaf-label-preserving isomorphism,
by finitely many NNIs alone. For fixed `X`, equal vertex count is equivalent to equal
reticulation number. The induction uses tree connectivity and three local triangle results.

Sources: K. T. Huber, V. Moulton and T. Wu, *Transforming phylogenetic networks: Moving beyond
tree space*, J. Theor. Biol. 404 (2016), 30–39, doi:10.1016/j.jtbi.2016.05.030;
arXiv:1601.01788, Theorem 3. -/
public theorem_wanted nni_connected (X : Type*) (hX : 3 ≤ Nat.card X) :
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
public theorem_wanted nni_triangle_connected (X : Type*) (hX : 3 ≤ Nat.card X)
    (A B : Phylogenetics.UnrootedNetwork X) : Relation.ReflTransGen Move A.shape B.shape :=
  moves_connected_of_nni_connected hX (❰nni_connected❱ X hX) A B

end Phylogenetics.UnrootedNetwork
