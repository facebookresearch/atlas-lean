# The integral third Stiefel–Whitney class

For an oriented finite-rank real vector bundle $V\to X$ over a CW complex, define
$W_3(V)=\beta(w_2(V))\in H^3(X;\mathbb Z)$, where $\beta$ is the coefficient
Bockstein for $0\to\mathbb Z\xrightarrow{\times2}\mathbb Z\to\mathbb Z/2\to0$.
It is the integral obstruction to lifting the oriented classifying map to
$B\mathrm{Spin}^c$, and $2W_3(V)=0$.

## Construction

Apply the coefficient connecting homomorphism to the actual second Stiefel–Whitney
class. Exactness makes its image killed by multiplication by $2$. The fibration
$K(\mathbb Z,2)\to B\mathrm{Spin}^c\to BSO\xrightarrow{\beta w_2}K(\mathbb Z,3)$
identifies it with the lifting obstruction.

## Depends on

- [CW complexes](../../../../../homotopy-theory/cw-complex.md)
- [Singular cohomology with coefficients](../../../../../homology-cohomology/singular-cohomology-coefficients.md)

## Sources

- Daniel S. Freed and Edward Witten, Anomalies in String Theory with D-Branes, Asian Journal of Mathematics 3 (1999), 819–852 — [checked edition](https://arxiv.org/abs/hep-th/9907189), §1, equations (1.5)–(1.6) and the preceding/following discussion, author-copy pp.5–6.
- Matthew Ando, Andrew Blumberg and David Gepner, Twists of K-theory and TMF, Proceedings of Symposia in Pure Mathematics 81 (2010), 27–63 — [checked edition](https://doi.org/10.1090/pspum/081/2681757), §7.1, equation (7.1): BSpin-c→BSO→K(Z, 3) with classβw₂.

## Expansion

1. Construct oriented real vector bundles/classifying maps and the actual mod-two second Stiefel–Whitney class.
2. Construct the coefficient short exact sequence of singular cochain complexes and its Bockstein/exactness, including the two-torsion consequence.
3. Construct the $B\mathrm{Spin}^c$ lifting fibration and identify its universal obstruction with $\beta w_2$.

A characteristic-class predicate or a Bockstein in a different coefficient theory does not supply these inputs.
