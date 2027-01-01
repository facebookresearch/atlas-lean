# Splitting branch values with fixed boundary monodromy

Fix an oriented closed disk with $k$ distinct prescribed interior points and a boundary base point. Label the $d\ge1$ sheets over the base point and fix a boundary monodromy $\sigma$ with $n$ cycles, including fixed letters. Suppose $k=d-n$. Choose simple branch loops about the points ordered so that their product represents the positive boundary loop, with matching conventions for monodromy and permutation multiplication.

Isomorphism classes of degree-$d$ branched covers of the disk with these labels and this boundary monodromy, simply branched at precisely the prescribed points, correspond bijectively to ordered length-$k$ transposition factorizations of $\sigma$. The source is allowed to be disconnected. Each cycle gives one disk component, having as many sheets as the length of that cycle.

## Depends on

- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md)
- A simple branch value has exactly one point of local degree two above it, with every other point unramified. Isomorphisms commute with the covering maps and preserve each sheet label.

## Proof depends on

- [Interleaving minimal factorizations on disjoint cycles](interleaving-minimal-factorizations-on-disjoint-cycles.md)
- The fundamental group of a disk punctured in $k$ points is free on a system of branch loops. Coverings with labelled fibre correspond to permutation actions, with components given by the orbits.
- A covering of a punctured disk extends over the centre by one point for each cycle of its local monodromy, using the model $z\mapsto z^e$ for a cycle of length $e$.
- [Classification of compact surfaces](../../../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md), for the disk when there is one boundary circle and Euler characteristic one.
- For a degree-$c$ branched cover of a disk with $s$ simple branch values the Euler characteristic is $c-s$, by lifting a triangulation with the branch values as vertices.

## Expansion

Check the boundary orientation in the application to the source. Construct the covering off the branch values and fill in each puncture. The minimal-length condition separates the supports of the boundary cycles. A component on $c$ sheets has one boundary circle and $c-1$ simple branch points, including the unramified case $c=1$.

## Sources

- T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*, Compositio Mathematica 135 (2003), DOI 10.1023/A:1021791611677, for the multiplicity problem. This is the local labelled covering count, not a count modulo simultaneous conjugation.
