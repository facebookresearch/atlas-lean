# A connected boundary neighborhood for real-analytic CR data

Let $U$ be a bounded connected nonempty open set in $\mathbb C^n$, $n\ge 2$, with connected boundary $M=\partial U$. Assume $M$ is a real-analytic hypersurface, locally the graph of one real-analytic function in real coordinates. Let $f:M\to\mathbb C$ be real analytic and CR: locally $f$ has a real-analytic ambient representative $g$ and, for a real defining function $r$ of $M$ with nonzero differential, at each point of the patch one has

$$
\sum_{j=1}^n b_j\,\partial_{\bar z_j}r=0
\quad\Longrightarrow\quad
\sum_{j=1}^n b_j\,\partial_{\bar z_j}g=0
\qquad(b\in\mathbb C^n).
$$

There are a connected open neighborhood $V$ of $\overline U$ and a compact set $K\subseteq V$ such that $V\setminus K$ is a connected neighborhood of $M$. On this neighborhood $V\setminus K$ there is a unique holomorphic function $G$ with $G|_M=f$.

## Depends on

- [Has Smooth Boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): the hypersurface charts in this statement must be real analytic, not merely smooth.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): use analytic order $\omega$ over $\mathbb R$ on the local open coordinate sets, for both the graph and the ambient representative of the boundary data.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): along the $j$th coordinate vector this is the ambient Wirtinger derivative $\partial_{\bar z_j}$; the defining-function equation selects the tangential combinations.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the boundary is a separate assumption from connectedness of the domain.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): $V$ contains the closure, while $G$ is required only on $V\setminus K$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability on $V\setminus K$.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the boundary and the closure of $U$ are compact.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): a finite choice of smaller boundary balls inside the local extension balls.
- [Identity theorem for agreement on a sequence](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md): uniqueness on transverse complex lines through a common real hypersurface patch.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): agreement on an open set determines the extensions on the connected intersection of two balls and determines the glued function on the connected boundary neighborhood.
- [Holomorphic coefficient sheaf condition](../../../../AlgebraicGeometry/hodge-theory/harmonic-bundles-and-nonabelian-hodge-theory/harmonic-holomorphic-modules/holomorphic-coefficient-sheaf-condition.md): gluing the compatible restrictions on the boundary balls.

## Expansion

Attach Severi's local extension theorem for real-analytic CR data on a real-analytic hypersurface (Lebl, Theorem 3.2.9, p. 115). It supplies extensions on both sides near each boundary point, before the finite cover and compatibility steps.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §4.3, proof of Corollary 4.3.3, pp. 136–137](https://www.jirka.org/scv/scv.pdf#page=136): the local balls, uniqueness and gluing on p. 136 and the compact core with connected complement on pp. 136–137. See [Theorem 3.2.9 on p. 115](https://www.jirka.org/scv/scv.pdf#page=115) for local extension, Definition 3.1.9 on p. 109 for the hypersurface, Definitions 3.2.1 and 3.2.3 on pp. 110–111 for real-analytic CR data, and §2.3 on pp. 63–64 for the tangential directions.
