# Isometry between closed spans from equal Gram matrices

Let $H$ and $G$ be Hilbert spaces over the same field $\mathbb K=\mathbb R$
or $\mathbb C$, with inner products linear in the second argument.
Let $(x_i)_{i\in I}$ in $H$ and $(y_i)_{i\in I}$ in $G$ satisfy

$$
\langle x_i,x_j\rangle_H=\langle y_i,y_j\rangle_G
\qquad(i,j\in I).
$$

There is a unique surjective linear isometry

$$
U:\overline{\operatorname{span}}_{\mathbb K}\{x_i:i\in I\}
\longrightarrow \overline{\operatorname{span}}_{\mathbb K}\{y_i:i\in I\}
\quad\text{with}\quad Ux_i=y_i\quad(i\in I).
$$

The index set is arbitrary and neither family need be linearly independent.
The map is between the closed spans, not necessarily between the ambient spaces.

## Depends on

- [Hilbert space](hilbert-space.md)
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Recording pairwise inner products](../../../LinearAlgebra/positive-definite-matrices/gram-matrices/recording-pairwise-inner-products.md)
- [Closed submodule of a module equipped with a topology](../../../Topology/topological-modules/closed-linear-subspace.md)
- [A norm-preserving semilinear map](../../banach-spaces/normed-spaces/linear-isometries-of-normed-spaces/a-norm-preserving-semilinear-map.md): use the identity on the scalar field.

## Proof depends on

- [The image of the linear combination map](../../../LinearAlgebra/bases-and-dimension/linear-combinations-and-spans/the-image-of-the-linear-combination-map.md): the two linear combination maps on the same space of finitely supported coefficients have dense ranges in the respective closed spans.
- [Positive-definite real or complex inner product](complex-inner-product-and-its-induced-norm.md): expand both inner products using conjugate linearity in the first variable.
- [Self-pairing as a squared seminorm](self-pairing-as-a-squared-seminorm.md): equal self-pairings give equal norms.
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality and homogeneity keep the closure of a span linear.
- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../../Topology/topological-spaces/closure-neighbourhood-characterization.md): each point of a closed span can be approximated arbitrarily closely by finite sums.
- [The closure of a subset of a topological space is closed](../../../Topology/topological-spaces/closure-is-closed.md)
- Mathlib `IsClosed.completeSpace_coe`: a closed subset of a complete uniform space is complete with the induced uniformity.
- [Isometric extension along maps with dense range](../../../Probability/markov-chains/autoregressive-processes/spectral-analysis-of-stationary-series/isometric-extension-along-maps-with-dense-range.md): extend the identity on coefficient families along the two combination maps, even when they have nonzero kernels.
- [The metric induced by a norm](../../banach-spaces/normed-spaces/normed-vector-spaces-and-scalar-multiplication/norm-induced-metric.md): a linear norm-preserving map preserves distances.
- [Isometries of extended pseudometric spaces are continuous](../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/continuity-of-isometries.md)
- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md): two points a distance $r>0$ apart have disjoint balls of radius $r/3$.
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md): the closed span is Hausdorff by the separation above.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): agreement on the generators gives agreement on their linear span, which is dense in the domain.

## Expansion

Formalize the norm identity on finitely supported coefficients and apply
the isometric extension without choosing representatives modulo linear relations.

## Sources

Derived from the inner product axioms and the isometric extension along dense maps.
