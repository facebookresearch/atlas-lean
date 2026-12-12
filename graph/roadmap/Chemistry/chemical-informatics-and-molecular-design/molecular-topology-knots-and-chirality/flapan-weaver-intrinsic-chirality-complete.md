# Flapan-Weaver Intrinsic Chirality of Complete Graphs

The complete graph $K_n$ is intrinsically chiral, meaning that every embedding of it in three-space is topologically chiral, exactly when $n = 4k + 3$ for some integer $k \ge 1$.

Let $n \ge 1$ and let $K_n$ be the complete graph on $n$ vertices. An embedding of $K_n$ is a tame (for example piecewise linear) subset $\Gamma \subset S^3$ homeomorphic to $K_n$, where $S^3 = \mathbb{R}^3 \cup \{\infty\}$. The embedded graph $\Gamma$ is topologically achiral if there is an orientation-reversing homeomorphism $h$ of $S^3$ with $h(\Gamma) = \Gamma$; otherwise $\Gamma$ is topologically chiral. The abstract graph is intrinsically chiral if every embedding of it is topologically chiral. Since every orientation-preserving homeomorphism of $S^3$ is isotopic to the identity, $\Gamma$ is topologically achiral if and only if it is ambient isotopic to its mirror image, and the notions agree for embeddings in $\mathbb{R}^3$.

**Theorem.** For $n \ge 1$, $K_n$ is intrinsically chiral if and only if $n = 4k + 3$ for some integer $k \ge 1$. For every other $n$, including $n = 3$, there is an embedding of $K_n$ in $S^3$ that is topologically achiral.

## Context

Intrinsic chirality is a property of a molecular graph alone that forces every spatial realization of the molecule to be chiral, independently of its geometry. The complete graphs give the cleanest classification and the model case for topological stereochemistry of polycyclic frameworks.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $n \ne 4k + 3$ with $k \ge 1$ one exhibits explicit embeddings invariant under an orientation-reversing map, built from reflections and rotary reflections of order $4$ acting on symmetrically placed vertices; the case $n = 3$ is a planar circle. For $n = 4k + 3$, an orientation-reversing homeomorphism preserving $\Gamma$ induces a permutation of the vertices, and the argument combines a combinatorial analysis of the possible cycle structures of this permutation on $4k + 3$ vertices with an integer-valued invariant of the embedded graph, built from linking numbers of disjoint cycles, that changes sign under orientation reversal but is forced by a parity count to be nonzero. The two facts are incompatible, so no such homeomorphism exists. Prerequisites are the sign reversal of linking numbers under orientation-reversing homeomorphisms, the invariance of the parity of the relevant sum of linking numbers under crossing changes (so it can be computed on one embedding), and the case analysis of vertex permutations of $K_{4k+3}$ that can be induced by such homeomorphisms.

## Sources

- [E. Flapan, N. Weaver, Intrinsic chirality of complete graphs, Proceedings of the American Mathematical Society 115 (1992) 233-236](https://doi.org/10.1090/S0002-9939-1992-1112490-5)
