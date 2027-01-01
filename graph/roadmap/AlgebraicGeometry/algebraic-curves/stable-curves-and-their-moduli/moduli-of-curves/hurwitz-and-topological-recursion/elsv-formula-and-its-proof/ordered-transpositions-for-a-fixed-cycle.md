# Ordered transpositions for a fixed cycle

Let $c\ge2$ and fix a cycle $\sigma$ of length $c$ on a set of $c$ letters. There are $c^{c-2}$ ordered tuples $(t_1,\ldots,t_{c-1})$ of transpositions on that set with $t_1\cdots t_{c-1}=\sigma$. For a singleton the identity has one empty factorization.

## Depends on

- A [transposition](../../../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md) exchanges two letters and fixes the others. A [cycle](../../../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/cycle.md) of length $c\ge2$ has one orbit of size $c$ on this set. Write products in the displayed order, with the rightmost factor acting first.
- The edge of a transposition is the unordered pair of letters it exchanges. A [tree](../../../../../../GraphTheory/paths-cycles-connectivity/trees/tree.md) is a nonempty connected graph without cycles.

## Proof depends on

- [Cut and join for multiplication by a transposition](../goulden-jackson-cut-and-join-equation.md), for the change in the cycle decomposition.
- [Cayley’s formula](../../../../../../GraphTheory/algebraic-graph-theory/part-01/cayley-formula.md) for spanning trees on a fixed vertex set.
- [Edge bound for a connected finite graph](../../../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-and-cycle-rank/connected-card-edges-ge.md) and [its equality case](../../../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-and-cycle-rank/connected-card-edges-eq-iff-is-acyclic.md).
- [Conjugacy by cycle type](../../../../../../GroupTheory/permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md). There are $(c-1)!$ cycles of length $c$ on these letters, by fixing the first letter in cyclic notation and ordering the rest.

## Expansion

Check the convention of counting factorizations of one fixed cycle against the source. A product that acts transitively forces the edge graph to be connected. Conversely, in any ordering of the edges of a tree, each new edge joins two current components. Prove by induction that these components are the cycle supports of the partial product. Count all ordered trees before fixing the cycle by conjugation.

## Sources

- T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*, Compositio Mathematica 135 (2003), DOI 10.1023/A:1021791611677, for the multiplicity problem. The fixed-cycle count is due to Dénes.
