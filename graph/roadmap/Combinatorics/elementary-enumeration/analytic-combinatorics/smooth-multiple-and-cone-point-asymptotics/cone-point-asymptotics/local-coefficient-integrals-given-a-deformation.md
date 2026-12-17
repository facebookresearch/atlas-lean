# Local coefficient integrals given a contour deformation

Let $F=P/Q=\sum_{r\in\mathbb Z^d}a_r z^r$ be a rational Laurent expansion on an open logarithmic convergence component $B$ of the complement of the amoeba of $Q$. Let the height $-r_*\cdot x$ for a unit direction $r_*$ have its unique minimum $m$ on $\overline B$ at $x_*\in\partial B$. Assume there are finitely many locally minimal arguments there, and at least one. Work on the logarithmic quotient $L=\mathbb R^d+i(\mathbb R/2\pi\mathbb Z)^d$ and set $f=F\circ\exp$.

Supply a smooth homotopy, in the complement of the zero set of $Q\circ\exp$, from a standard log fibre over $b\in B$ to an angular graph $\Phi(y)=p(y)+iy$. Use fixed disjoint angular balls $U_j$ about the locally minimal arguments for $r_*$. Assume that outside those balls the endpoint has height at most $m-\sigma$ in direction $r_*$ for some $\sigma>0$.

Then for some $c<m$, as $\|r\|\to\infty$ with $r/\|r\|$ in a sufficiently small neighbourhood of $r_*$,

$$a_r=\frac{1}{(2\pi i)^d}\sum_j\int_{U_j}\Phi^*\big(e^{-r\cdot z}f(z)\,dz_1\wedge\cdots\wedge dz_d\big)+O(e^{c\|r\|}).$$

Each pullback integral has the original angular orientation.

## Depends on

- [Directional logarithmic height](../smooth-point-asymptotics/directional-logarithmic-height.md)
- [Log-modulus fibres](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/log-modulus-fibre.md)
- [Domain of absolute convergence of a Laurent series](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-convergence-domain.md)
- [Locally minimal arguments on a logarithmic fibre](locally-minimal-arguments.md)

## Proof depends on

- [Laurent coefficients from a log-modulus fibre](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §6.1, Theorem 6.4 and (6.1), printed pp. 152–153; Appendix A, Theorem A.24, printed p. 475; §11.3, the exterior gap and Cauchy argument preceding Corollary 11.35 and its first integral only, printed pp. 378–379. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
