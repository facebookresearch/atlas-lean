# Holomorphic contour integrals are invariant under free homotopy of loops

Let $U\subseteq\mathbb C$ be open and $f:U\to\mathbb C$ holomorphic. Let $\gamma_0,\gamma_1:[a,b]\to U$, with $a<b$, be closed piecewise $C^1$ paths, regular on every smooth piece (including its one-sided endpoint velocities). Suppose a continuous map $H:[a,b]\times[0,1]\to U$ deforms one into the other: $H(t,0)=\gamma_0(t)$, $H(t,1)=\gamma_1(t)$, and $H(a,s)=H(b,s)$ for every $s$. The common endpoint of each intermediate loop may move with $s$.

Then

$$\int_{\gamma_0} f(z)\,dz=\int_{\gamma_1} f(z)\,dz.$$

In particular, the integral of $f$ along a closed piecewise $C^1$ path as above is zero if the path can be contracted to a point through continuous closed loops in $U$. In this case the terminal loop is constant and its integral is zero by convention. No integrals over the intermediate loops are needed.

## Depends on

- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md)
- [Nullhomotopic map](../../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/nullhomotopic-map.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)
- [Piecewise smooth path in the complex plane](../contour-integrals-and-antiderivatives/piecewise-smooth-plane-path.md)
- [Complex integral along a piecewise smooth path](../contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md)

## Proof depends on

- [Winding number and null homology for a planar cycle](../isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md)
- [Homology of two planar cycles in an open set](homology-of-two-planar-cycles-in-an-open-set.md)
- [Holomorphic integrals agree on cycles with the same exterior winding numbers](holomorphic-integrals-on-homologous-planar-cycles.md)
- [Cauchy's theorem for cycles](sum-curve-integral-eq-zero.md)

## Expansion

- The winding number of a continuous closed path and its agreement with the contour-integral winding number for the regular piecewise $C^1$ loops above (Lebl, Lemma 4.5.3, p. 110, and Definition 4.5.4, p. 111).
- Invariance of exterior winding numbers under a continuous free homotopy of loops (Lebl, Proposition 4.5.6, pp. 111–112).

## Related topics

- [Homologous rectilinear cycles have equal integrals](../contour-integrals-over-rectangles/integral-eq-of-homologous-in.md): this compares rectilinear cycles using a rectangle-filling condition, rather than arbitrary piecewise smooth loops under a continuous deformation.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=112), v1.10 (November 5, 2026), §4.5.1, Definition 4.5.1 (p. 109), Proposition 4.5.6 (p. 111), Corollary 4.5.7 and Theorem 4.5.8 (p. 112). The comparison of integrals on homologous cycles is Corollary 4.2.5 (p. 98); the regular path convention is Definition 3.1.1 (p. 52).
