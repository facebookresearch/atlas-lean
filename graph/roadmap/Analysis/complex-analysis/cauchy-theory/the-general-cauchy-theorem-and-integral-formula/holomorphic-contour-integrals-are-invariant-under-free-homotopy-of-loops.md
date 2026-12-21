# Holomorphic contour integrals are invariant under free homotopy of loops

Let $U\subseteq\mathbb C$ be open and $f:U\to\mathbb C$ holomorphic. Let $\gamma_0,\gamma_1:[a,b]\to U$, with $a<b$, be closed piecewise $C^1$ paths, regular on every smooth piece (including its one-sided endpoint velocities). Suppose a continuous map $H:[a,b]\times[0,1]\to U$ deforms one into the other: $H(t,0)=\gamma_0(t)$, $H(t,1)=\gamma_1(t)$, and $H(a,s)=H(b,s)$ for every $s$. The common endpoint of each intermediate loop may move with $s$.

Then

$$\int_{\gamma_0} f(z)\,dz=\int_{\gamma_1} f(z)\,dz.$$

In particular, the integral of $f$ along a closed piecewise $C^1$ path as above is zero if the path can be contracted to a point through continuous closed loops in $U$. In this case the terminal loop is constant and its integral is zero by convention. No integrals over the intermediate loops are needed.

## Depends on

- [Homotopy of continuous maps](../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md): view each closed path as a continuous map from the parameter interval with its endpoints identified.
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): each slice of the deformation is a continuous path.
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): complex differentiability throughout the open set.
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the integral uses $f(\gamma(t))\gamma'(t)$ on each regular piece.

## Proof depends on

- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): for either regular endpoint loop and a point $p$ outside $U$, use the constant density $1$ and divide by $2\pi i$ to obtain the winding number.
- [Cauchy's theorem for a curve minus small circles](../isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md): for the contraction case, use the empty family of circles once all exterior winding numbers are known to vanish.

## Expansion

Attach the winding number of a continuous closed path and its agreement with the contour-integral winding number for closed piecewise $C^1$ paths (Lebl, Lemma 4.5.3, p. 110, and Definition 4.5.4, p. 111), invariance of the exterior winding numbers under a continuous free loop homotopy (Proposition 4.5.6, pp. 111–112), and the equality of holomorphic integrals over two homologous cycles (Corollary 4.2.5, p. 98).

## Related topics

- [Homologous rectilinear cycles have equal integrals](../contour-integrals-over-rectangles/integral-eq-of-homologous-in.md): this compares rectilinear cycles using a rectangle-filling condition, rather than arbitrary piecewise smooth loops under a continuous deformation.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=112), v1.10 (November 5, 2026), §4.5.1, Definition 4.5.1 (p. 109), Proposition 4.5.6 (p. 111), Corollary 4.5.7 and Theorem 4.5.8 (p. 112). The comparison of integrals on homologous cycles is Corollary 4.2.5 (p. 98); the regular path convention is Definition 3.1.1 (p. 52).
