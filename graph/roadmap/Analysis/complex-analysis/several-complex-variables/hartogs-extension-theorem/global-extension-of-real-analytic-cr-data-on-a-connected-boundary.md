# Real-analytic CR boundary data extend past the closure of a bounded domain

Let $n\ge2$ and let $U\subseteq\mathbb C^n$ be a bounded domain whose boundary is a connected real-analytic hypersurface. Suppose $f:\partial U\to\mathbb C$ is real analytic on that hypersurface and is CR: its tangential derivatives along all antiholomorphic tangent vectors vanish. Then there are an open neighborhood $U'$ of $\overline U$ in $\mathbb C^n$ and a holomorphic function $F:U'\to\mathbb C$ with $F|_{\partial U}=f$.

Thus a single extension covers both the interior and a neighborhood of its boundary. There is no convexity or sign condition on the Levi form.

## Depends on

- [Has Smooth Boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): the hypersurface charts in this statement must be real analytic, not merely smooth.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the boundary is a separate assumption from connectedness of the domain.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the open set of extension contains the closure, not only the original domain.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphicity in the open neighborhood is complex differentiability there.

## Proof depends on

- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): boundedness makes the closed boundary compact. Start from local extensions in balls centered on the boundary and choose a finite collar cover; compactness alone does not give the required overlap compatibility.
- [Holomorphic coefficient sheaf condition](../../../../AlgebraicGeometry/not-yet-classified/harmonic-holomorphic-modules/holomorphic-coefficient-sheaf-condition.md): once uniqueness on the common hypersurface patches gives agreement on the overlaps, glue the local functions into one holomorphic function on a neighborhood of the boundary.
- [Hartogs extension theorem](hartogs-extension.md): write the collar as $U'\setminus K$ inside a connected neighborhood of the closure, with compact core $K$. The source uses connectedness of the boundary and boundedness to absorb any bounded complementary components into the core so that its complement in the neighborhood is connected. Hartogs then fills the compact core without changing the boundary values.

## Expansion

Attach the local real-analytic CR extension (Theorem 3.2.9), the compatible collar and uniqueness on overlapping hypersurface patches, and the connected-complement construction on pp. 136–137 before invoking Hartogs.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=136), v4.5 (December 9, 2026), §4.3, Corollary 4.3.3 (Severi) and proof, pp. 136–137, using Theorem 3.2.9, p. 115, and Theorem 4.3.1, pp. 135–136. Real-analytic and tangential CR data on a hypersurface are described in §3.2, Definitions 3.2.1 and 3.2.3, pp. 110–111.
