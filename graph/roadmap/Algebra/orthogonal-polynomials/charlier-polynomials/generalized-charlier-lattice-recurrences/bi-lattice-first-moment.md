# First moment of the positive Charlier bi-lattice measure

Let $\mu$ be the positive generalized Charlier bi-lattice measure with parameters $a,\beta,c_1,c_2$. Write $z=2\sqrt a$. For $z>0$ and real $\nu>-2$, use the modified Bessel function of the first kind

$$
I_\nu(z)=\sum_{k=0}^\infty\frac{(z/2)^{2k+\nu}}{k!}\,\frac{1}{\Gamma(k+\nu+1)},
$$

with the reciprocal Gamma factor at $-1<u\le 0$ interpreted as $1/\Gamma(u)=u/\Gamma(u+1)$, so it is zero at $u=0$. The identity function is absolutely integrable against $\mu$, and its unnormalized first moment is

$$
\int_{\mathbb R}x\,d\mu(x)=\Gamma(\beta)(\sqrt a)^{2-\beta}\bigl(c_1 I_{\beta}(z)+c_2 I_{-\beta}(z)\bigr).
$$

## Depends on

- [Positive generalized Charlier bi-lattice measure](positive-bi-lattice-measure.md)

## Proof depends on

None.

## Sources

- Christophe Smet and Walter Van Assche, “Orthogonal polynomials on a bi-lattice,” Constructive Approximation 36 (2012), 215–242, doi:10.1007/s00365-011-9145-8, arXiv:1101.1817v1, §2.1, proof of Theorem 2.1, p. 8; §2.2, proof of Theorem 2.2, p. 11; proof of Theorem 2.3, first-moment formula, p. 12.
