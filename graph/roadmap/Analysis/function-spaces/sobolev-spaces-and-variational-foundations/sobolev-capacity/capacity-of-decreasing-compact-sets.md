# Sobolev capacity of decreasing compact sets

For $1<p<\infty$, let $K_1\supseteq K_2\supseteq\cdots$ be compact subsets of $\mathbb R^n$. Then

$$
\operatorname{cap}_p\!\left(\bigcap_{j=1}^{\infty}K_j\right)
=\lim_{j\to\infty}\operatorname{cap}_p(K_j),
$$

where $\operatorname{cap}_p$ denotes inhomogeneous Sobolev capacity.

## Depends on

- [Inhomogeneous Sobolev capacity](inhomogeneous-sobolev-capacity.md): the variational capacity uses the full first-order energy on Euclidean space.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): each $K_j$ is compact in the ambient Euclidean space.

## Proof depends on

- [Sobolev capacity is an outer measure](sobolev-capacity-is-an-outer-measure.md): monotonicity gives one inequality and compares a late compact set with an enclosing open set.
- [Outer regularity of Sobolev capacity](outer-regularity-of-sobolev-capacity.md): approximate the capacity of the intersection by that of an open superset.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): put the first compact set inside an open ball. A cutoff equal to one on that ball, linear in the radius on the surrounding annulus and zero beyond the doubled ball has finite Sobolev energy, so the capacity of the intersection is finite.
- [A compact subset of a Hausdorff space is closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md) and [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): an open neighbourhood of the intersection and the complements of the $K_j$ cover $K_1$. A finite subcover and nesting put some $K_j$ inside that neighbourhood.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.1, “Sobolev capacity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=100), Department of Mathematics, Aalto University, 2026, Theorem 4.7 and proof, printed pp. 97–98; Remark 4.8 on p. 98 discusses the compactness hypothesis. For finiteness, the proof on p. 97 invokes §4.2, Remarks 4.12(1), using the cutoff of Lemma 4.11, p. 99.
