# Sachs peak–valley characterization of Kekuléan benzenoids

A benzenoid system has a Kekulé structure exactly when it has as many peaks as valleys and its peaks can be joined to its valleys by pairwise disjoint monotone paths, equivalently when every straight cut segment satisfies a colour-balance inequality.

Use the hexagonal lattice with vertical edges, benzenoid systems $B$, Kekulé structures, peaks, valleys and monotone paths as in the [John–Sachs determinant theorem](john-sachs-determinant-theorem-for-benzenoids.md), and colour the vertices of $B$ properly black and white, with $n_{\mathrm b}(X)$ and $n_{\mathrm w}(X)$ the numbers of black and white vertices of a subgraph $X$. A *cut segment* of $B$ is a straight line segment, perpendicular to one of the three lattice edge directions, whose two endpoints lie on the perimeter, which meets the perimeter only at its endpoints and which passes through the midpoints of the edges it crosses. The set $S$ of crossed edges consists of parallel edges whose black ends all lie on the same side of the segment; deleting $S$ leaves exactly two components, and $B_S$ denotes the one containing the black ends of the edges of $S$.

**Theorem.** For a benzenoid system $B$ the following are equivalent.

1. $B$ has a Kekulé structure.
2. $B$ has $k$ peaks and $k$ valleys for some $k$, and there are $k$ pairwise vertex-disjoint monotone paths each joining a peak to a valley.
3. $n_{\mathrm b}(B)=n_{\mathrm w}(B)$, and for every cut segment with crossed edge set $S$,

$$0\le n_{\mathrm b}(B_S)-n_{\mathrm w}(B_S)\le\lvert S\rvert .$$

## Context

Research-level mathematical chemistry. Sachs proved the cut criterion for hexagonal systems, and the equivalent peak–valley form is also associated with work of Zhang, Chen and Guo; the criteria turn the existence of a Kekulé structure, a matching problem, into finitely many counting checks along straight lines in three directions. The balance condition alone is not sufficient: there are balanced non-Kekuléan benzenoids.

## Depends on

- [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md)

## Proof depends on

- [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md)

## Expansion

(1)⇔(2) is the bijection between Kekulé structures and disjoint peak-to-valley monotone path families in the John–Sachs theorem, together with $n_{\mathrm b}-n_{\mathrm w}=p-v$. (1)⇒(3): in a perfect matching every white vertex of $B_S$ is matched inside $B_S$, because an edge of $S$ has its white end outside $B_S$, so $n_{\mathrm b}(B_S)-n_{\mathrm w}(B_S)$ is the number of matched edges of $S$. (3)⇒(1) is the hard direction: by Menger's theorem in the acyclic network of downward edges, the disjoint monotone paths of (2) exist unless some vertex separator is smaller than $k$, and a minimal obstruction can be straightened, using the geometry of the hexagonal lattice and simple connectedness of $B$, into a cut segment violating the inequality. Missing prerequisites on the graph: cut segments of benzenoid systems with the two-component lemma and the same-side colour lemma, and Menger's theorem for vertex-disjoint paths in finite digraphs.

## Sources

- Horst Sachs, *Perfect matchings in hexagonal systems*, Combinatorica 4 (1984), no. 1, 89–99. <https://doi.org/10.1007/bf02579161>
- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, Springer, 1988. <https://doi.org/10.1007/978-3-662-00892-8>
