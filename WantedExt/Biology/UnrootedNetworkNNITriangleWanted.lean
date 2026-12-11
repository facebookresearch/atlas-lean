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

/-- For a taxon set `X` with at least three elements, any two finite connected unrooted binary
networks on `X` with the same number of vertices are joined, up to leaf-label-preserving
isomorphism, by a finite sequence of NNI operations alone. For fixed `X` the hypothesis is
equivalently equality of reticulation numbers. This is the remaining fixed-tier proof obligation.

Sources: K. T. Huber, V. Moulton and T. Wu, *Transforming phylogenetic networks: Moving beyond
tree space*, J. Theor. Biol. 404 (2016), 30–39, doi:10.1016/j.jtbi.2016.05.030;
arXiv:1601.01788, Theorem 3. -/
public theorem_wanted nni_connected (X : Type*) : 3 ≤ Nat.card X →
    ∀ A B : Phylogenetics.UnrootedNetwork X, Nat.card A.Vertex = Nat.card B.Vertex →
      Relation.ReflTransGen NNI A.shape B.shape

/-- For a taxon set `X` with at least three elements, any two finite connected unrooted binary
networks on `X`, without restriction on their reticulation numbers, are joined up to
leaf-label-preserving isomorphism by finitely many NNI and triangle expansions or contractions.
The reduction below uses only fixed-tier NNI connectivity.

Sources: K. T. Huber, V. Moulton and T. Wu, *Transforming phylogenetic networks: Moving beyond
tree space*, J. Theor. Biol. 404 (2016), 30–39, doi:10.1016/j.jtbi.2016.05.030;
arXiv:1601.01788, Theorem 4. -/
public theorem_wanted nni_triangle_connected (X : Type*) (hX : 3 ≤ Nat.card X)
    (A B : Phylogenetics.UnrootedNetwork X) : Relation.ReflTransGen Move A.shape B.shape :=
  moves_connected_of_nni_connected hX (❰nni_connected❱ X hX) A B

end Phylogenetics.UnrootedNetwork
