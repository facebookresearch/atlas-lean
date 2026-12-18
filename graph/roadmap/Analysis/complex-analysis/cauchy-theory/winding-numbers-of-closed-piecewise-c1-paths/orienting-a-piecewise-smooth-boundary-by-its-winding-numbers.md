# Orienting a piecewise smooth boundary by its winding numbers

Let $U\subset\mathbb C$ be bounded and open. Suppose $\partial U$ is the disjoint union of the images of finitely many simple closed piecewise-$C^1$ paths. Here each smooth piece has nonvanishing velocity up to its ends, with one-sided derivatives there. Assume also that every boundary point is in the closure of $\mathbb C\setminus\overline U$.

The boundary paths can be oriented so that their sum is a cycle $\Gamma$ with

$$n(\Gamma;z)=\begin{cases}1,&z\in U,\\0,&z\in\mathbb C\setminus\overline U.\end{cases}$$

Here $n(\Gamma;z)=(2\pi i)^{-1}\int_\Gamma (\zeta-z)^{-1}\,d\zeta$ is the sum of the winding numbers of the oriented paths. It is evaluated only off their images. The zero case includes the holes, not just the unbounded exterior. No connectedness of $U$ is required.

## Depends on

- [Complex integral along a piecewise smooth path](../contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md): integrate on each smooth path with its given orientation.
- [Piecewise smooth path in the complex plane](../contour-integrals-and-antiderivatives/piecewise-smooth-plane-path.md): Lebl also requires nonzero velocity up to the one-sided endpoints.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the boundary paths cover the frontier, not the filled set.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): every neighborhood of a boundary point must meet the exterior of the closure, not merely the complement of $U$.

## Proof depends on


- [Jordan Curve](../../../../Topology/not-yet-classified/jordan-curve-separation.md): each boundary curve separates a bounded inside from an unbounded outside. The local two-sided boundary condition assigns each curve to a single component of the open set.
- [Winding numbers vanish near infinity](eventually-winding-number-eq-zero.md): the index vanishes near infinity. Since it is constant on a complementary component, each individual curve has index zero throughout its exterior.
- [Winding Number symm](winding-number-symm.md): on a connected component of the open set, orient the outer curve so that its interior index is one and reverse the curves surrounding the holes. At a point in a hole the outer contribution is canceled by its hole curve. Add the component cycles for the general bounded open set.
- [Local two-sided separation by a regular arc](local-two-sided-separation-of-arcs.md)
- [Winding number is constant on complementary components](winding-number-constant-on-components.md)
- [The interior winding number of a simple closed path is a sign](interior-winding-of-a-simple-closed-path.md)
- [Each boundary curve borders exactly one component](boundary-curve-borders-one-component.md)

## Related topics

- [Analytic grid index equals discrete cell multiplicity](../../../not-yet-classified/admissible-grid/part-05/has-discrete-residue-formula-2.md): the grid formula starts with selected square cells and an already reduced boundary. Here the curves of a general piecewise smooth boundary must be oriented.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=120), v1.10 (November 5, 2026), §4.7, Definition 4.7.1, p. 116; Lemma 4.7.2 and Theorem 4.7.3, pp. 117–119; Proposition 4.7.4 and proof, pp. 120–121. For regular paths see Definition 3.1.1, p. 52; for winding numbers see §4.1, Definition 4.1.1 and Proposition 4.1.3, pp. 94–95.
