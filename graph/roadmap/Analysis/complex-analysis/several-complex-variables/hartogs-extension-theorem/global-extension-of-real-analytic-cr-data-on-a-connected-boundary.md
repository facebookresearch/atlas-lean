# Real-analytic CR boundary data extend past the closure of a bounded domain

Let $n\ge2$ and let $U\subset\mathbb C^n$ be a bounded connected open set. Its boundary $M=\partial U$ is a connected real-analytic hypersurface: locally it is a graph in real coordinates of a real-analytic function. Let $f:M\to\mathbb C$ be real analytic on $M$, meaning that near each point of $M$ it is the restriction of a real-analytic function $g$ on an ambient open set.

Assume that $f$ is CR. In local coordinates with a real defining function $r$ for $M$, this means that at each $p\in M$, $\sum_j b_j\,\partial_{\bar z_j}g(p)=0$ for every $b\in\mathbb C^n$ with $\sum_j b_j\,\partial_{\bar z_j}r(p)=0$. Then there are an open neighborhood $U'$ of $\overline U$ and a holomorphic function $F:U'\to\mathbb C$ whose restriction to $M$ is $f$.

Thus a single extension covers both the interior and a neighborhood of its boundary. There is no convexity or sign condition on the Levi form.

## Depends on

- [Has Smooth Boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): the hypersurface charts in this statement must be real analytic, not merely smooth.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): use analytic order $\omega$ over $\mathbb R$ on the local open coordinate sets, for both the graph and the ambient representative of the boundary data.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): along the $j$th coordinate vector this is the ambient Wirtinger derivative $\partial_{\bar z_j}$; the defining-function equation selects the tangential combinations.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the boundary is a separate assumption from connectedness of the domain.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the open set of extension contains the closure, not only the original domain.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphicity in the open neighborhood is complex differentiability there.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the boundary is closed and bounded in Euclidean space, hence compact.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): extract a finite subcover of boundary neighborhoods; compatibility on overlaps is a separate input.
- [Holomorphic coefficient sheaf condition](../../../../AlgebraicGeometry/hodge-theory/harmonic-bundles-and-nonabelian-hodge-theory/harmonic-holomorphic-modules/holomorphic-coefficient-sheaf-condition.md): once uniqueness on the common hypersurface patches gives agreement on the overlaps, glue the local functions into one holomorphic function on a neighborhood of the boundary.
- [Hartogs extension theorem](hartogs-extension.md): write the collar as $U'\setminus K$ inside a connected neighborhood of the closure, with compact core $K$. The source uses connectedness of the boundary and boundedness to absorb any bounded complementary components into the core so that its complement in the neighborhood is connected. Hartogs then fills the compact core without changing the boundary values.

## Expansion

Attach the local real-analytic CR extension (Theorem 3.2.9), the compatible collar and uniqueness on overlapping hypersurface patches, and the connected-complement construction on pp. 136–137 before invoking Hartogs.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §4.3, Corollary 4.3.3 (Severi) and proof, pp. 136–137](https://www.jirka.org/scv/scv.pdf#page=136). The proof uses local extension (Theorem 3.2.9, p. 115) and compact-hole Hartogs extension (Theorem 4.3.1, pp. 135–136). For the hypersurface, its data and the tangential CR condition see Definition 3.1.9, p. 109, Definitions 3.2.1 and 3.2.3, pp. 110–111, and the type $(0,1)$ tangent space in §2.3, pp. 63–64.
