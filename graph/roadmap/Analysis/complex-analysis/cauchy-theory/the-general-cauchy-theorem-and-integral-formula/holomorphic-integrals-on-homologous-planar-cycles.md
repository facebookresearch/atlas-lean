# Holomorphic integrals agree on cycles with the same exterior winding numbers

Let $U\subseteq\mathbb C$ be open and let $f:U\to\mathbb C$ be holomorphic. Let $\Gamma_0$ and $\Gamma_1$ be cycles in $U$: each is a chain representable by a finite integer combination of closed piecewise $C^1$ paths in $U$, regular on every smooth piece, including its one-sided endpoint velocities. Integrals over a cycle are taken with these signed multiplicities. For $a$ off its trace the winding number is

$$
n(\Gamma;a)=\frac{1}{2\pi i}\int_\Gamma\frac{dz}{z-a}.
$$

If the two cycles are homologous in $U$, that is, if $n(\Gamma_0;a)=n(\Gamma_1;a)$ for every $a\in\mathbb C\setminus U$, then

$$
\int_{\Gamma_0} f(z)\,dz=\int_{\Gamma_1} f(z)\,dz.
$$

The two exterior winding numbers need not be zero: it is their difference that must vanish.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)
- [Winding number and null homology for a planar cycle](../isolated-singularities-laurent-series-and-residues/argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md): the cycle and winding number conventions.
- [Homology of two planar cycles in an open set](homology-of-two-planar-cycles-in-an-open-set.md)

## Proof depends on

- [Cauchy's theorem for cycles](sum-curve-integral-eq-zero.md): apply the null-cycle theorem to $\Gamma_0-\Gamma_1$.

## Related results

- [Homologous rectilinear cycles have equal integrals](../contour-integrals-over-rectangles/integral-eq-of-homologous-in.md): for rectilinear cycles one can use a rectangle filling supported in the set; no such filling is assumed here.
- [Cauchy's theorem for a curve minus small circles](../isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md): the comparison between a closed path and a sum of small circles is a special case.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=98), v1.10 (November 5, 2026), §4.2, Theorem 4.2.3, Definition 4.2.4 and Corollary 4.2.5 with its proof, p. 98. For the path integral and the signed sum see Definitions 3.1.1 and 3.1.3 (pp. 52–53), Definition 3.1.9 (pp. 58–59), Definition 3.2.5 (p. 61) and Definition 4.1.1 (p. 94).
