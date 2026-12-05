# Wood's two-bend drawing theorem for maximum degree at most five

Every finite simple graph of maximum degree at most five has a three-dimensional orthogonal point-drawing in general position with exactly two bends on each edge (Wood, Theorem 10). General position means that no two placed vertices are in a common grid-plane: for each of the three coordinates, the values at distinct vertices are distinct.

## Depends on

- [Three-dimensional orthogonal point-drawing](three-dimensional-orthogonal-point-drawings.md)

## Proof depends on

- [Brooks' theorem](../../../../GraphTheory/graph-coloring/part-01/brooks.md), used in Wood's proof of Lemma 9 to three-colour the auxiliary constraint graph after reduction.

Wood's diagonal-layout-and-movement construction chooses vertex orderings and assigns a sign and coordinate axis to each outgoing arc. The sign rules and the proper three-colouring of the auxiliary graph from Lemma 9 give the signed port assignment of condition (1): at a vertex, at most one outgoing arc uses a given signed axis. The proof of Theorem 10 checks that the resulting layout and assignments meet the hypotheses of the general-position drawing construction in Theorem 2.

The proof then identifies the arcs anchored by edge construction as exactly the special arcs. When the maximum degree is at most five there are no special arcs, hence no initially anchored routes. In this case crossing removal introduces no anchors, leaving a crossing-free drawing with two bends on every edge. These steps use Wood's edge construction and crossing removal, not just the existence of a port assignment.

## Sources

- David R. Wood, [*Optimal three-dimensional orthogonal graph drawing in the general position model*](https://users.monash.edu/~davidwo/papers/Wood-TCS03.pdf), *Theoretical Computer Science* 299 (2003), 151–178, DOI 10.1016/S0304-3975(02)00044-0. General position: p. 153; condition (1): p. 157; edge construction and crossing removal (Lemma 1 and Theorem 2): §§2.2–2.3, pp. 158–163; port assignment and Lemma 9: §3.2, pp. 170–173; Theorem 10 and proof: pp. 173–176.
