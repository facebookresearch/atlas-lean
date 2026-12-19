# Controlling polynomials on the Levi side by their boundary patch values

In coordinates $(\zeta,z',w)\in\mathbb C\times\mathbb C^{n-2}\times\mathbb C$, $n\ge2$, suppose a smooth real hypersurface $M$ near zero is given by $r=0$, with

$$r(\zeta,z',w)=|\zeta|^2+\sum_{j=2}^{n-1}\sigma_j|z_j|^2+E(\zeta,z',\operatorname{Re}w)-\operatorname{Im}w,$$

where $\sigma_j\in\{-1,0,1\}$ and the smooth real remainder is of order at least three at zero. Let $K\subset M$ be a compact neighborhood of zero relative to $M$. There is a disc $D$ about zero in the $\zeta$-plane and a neighborhood $W$ of zero in the remaining coordinates such that for every $y=(z',w)\in W$, the boundary of

$$G_y=\{\zeta\in D:r(\zeta,y)<0\}$$

in the whole $\zeta$-plane satisfies $\partial G_y\times\{y\}\subset K$. In particular, for any complex polynomials $P,Q$ in the $n$ coordinates and every $(\zeta,y)\in D\times W$ with $r(\zeta,y)<0$,

$$|P(\zeta,y)-Q(\zeta,y)|\le\sup_K |P-Q|.$$

The choice of $D,W$ does not depend on the polynomials. A polynomial sequence uniformly Cauchy on $K$ is therefore uniformly Cauchy on the whole indicated side, not merely on each slice separately.

## Depends on

- [Local defining function](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md): the sign convention is that the side to be estimated is the open set $r<0$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness of $r$ and of the remainder $E$ is meant in the underlying real variables.
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md): $P$ and $Q$ are complex polynomials in $\zeta,z',w$.
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the patch contains a neighborhood of zero in the hypersurface. Slice boundaries are taken in the complex line with all other coordinates fixed.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the slice boundary could a priori meet the rim of the coordinate disc; excluding this is what puts it on the given patch.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness of the boundary patch ensures that the supremum of each polynomial difference there is finite.

## Proof depends on

- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): first shrink the coordinate neighborhood so its part of $M$ is in $K$. At $y=0$ the defining function is $|\zeta|^2+O(|\zeta|^3)$. On the circle of any sufficiently small fixed radius it is at least half the squared radius. By continuity and compactness of this circle the positive minimum persists for all $y$ in one neighborhood $W$: cover the circle by finitely many arcs on each of which a parameter neighborhood works, then intersect the parameter neighborhoods. Shrink $W$ so $\overline D\times W$ stays in the chosen chart.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): for fixed $y$, each point of $\partial D$ has a neighborhood where $r(\cdot,y)>0$, and so is not in $\overline{G_y}$. Inside $D$, a point of $\partial G_y$ must have $r=0$ by continuity. This proves the patch inclusion. Each connected component of $G_y$ is open, since small discs are connected; a boundary point of a component cannot belong to $G_y$, since a small disc there meeting the component would be contained in it.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): given a point of $G_y$, consider its bounded component $C$. Its closure is compact and $|P-Q|$ on the slice attains a maximum there. The boundary of $C$ is nonempty and is contained in $\partial G_y$, hence its values are bounded by the same supremum on $K$.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): if a maximum occurs inside $C$, the polynomial difference restricted to the line is constant on $C$, hence on its closure by continuity. In either case the boundary bounds the interior. This uses no smoothness or simple connectivity of the slice boundary.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=127), v4.5 (December 9, 2026), §3.4, proof of Theorem 3.4.1(i), pp. 126–127 and Figure 3.4. Lebl first arranges positivity on the rim of the disc, then uses the maximum principle for the differences of the approximating polynomials. The remark at the end of p. 127 notes that the argument does not need the slices to be simply connected.
