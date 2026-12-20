# Holomorphic integrals agree on cycles with the same exterior winding numbers

Let $U\subseteq\mathbb C$ be open and let $f:U\to\mathbb C$ be holomorphic. Let $\Gamma_0$ and $\Gamma_1$ be cycles in $U$: each is a chain representable by a finite integer combination of closed piecewise $C^1$ paths in $U$, regular on every smooth piece, including its one-sided endpoint velocities. Integrals over a cycle are taken with these signed multiplicities. For $a$ off its trace the winding number is

$$n(\Gamma;a)=\frac{1}{2\pi i}\int_\Gamma\frac{dz}{z-a}.$$

If $n(\Gamma_0;a)=n(\Gamma_1;a)$ for every $a\in\mathbb C\setminus U$, the cycles are called *homologous in $U$*, and

$$\int_{\Gamma_0} f(z)\,dz=\int_{\Gamma_1} f(z)\,dz.$$

The two exterior winding numbers need not be zero: it is their difference that must vanish.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): the function is complex differentiable throughout the open set.
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the closed path representatives need not have a common base point.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): use the real parameter on each smooth piece.
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the winding number on each representative is the Cauchy integral of density one divided by $2\pi i$.

## Proof depends on

- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): use the path integral in its parameter form on each piece. In the difference cycle $\Gamma_0-\Gamma_1$, negate the multiplicities of the second cycle. Both its integral of $f$ and its integral of $1/(z-a)$ are the corresponding differences, by the signed-sum definition. Thus the difference cycle is homologous to zero in $U$.

## Expansion

Attach the general null-cycle theorem (Lebl, Theorem 4.2.3, p. 98): a finite integer combination of closed piecewise $C^1$ paths in $U$ whose winding number vanishes everywhere outside $U$ has zero integral against every holomorphic function on $U$.

## Related topics

- [Homologous rectilinear cycles have equal integrals](../contour-integrals-over-rectangles/integral-eq-of-homologous-in.md): for rectilinear cycles one can use a rectangle filling supported in the set; no such filling is assumed here.
- [Cauchy's theorem for a curve minus small circles](../isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md): the comparison between a closed path and a sum of small circles is a special case.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=98), v1.10 (November 5, 2026), §4.2, Definition 4.2.4 and Corollary 4.2.5, printed p. 98. The proof applies Theorem 4.2.3 on the same page to the difference cycle. For the path, cycle and winding number conventions see Definition 3.1.1 (p. 52), Definition 3.2.5 (p. 61), and Definition 4.1.1 (p. 94).
