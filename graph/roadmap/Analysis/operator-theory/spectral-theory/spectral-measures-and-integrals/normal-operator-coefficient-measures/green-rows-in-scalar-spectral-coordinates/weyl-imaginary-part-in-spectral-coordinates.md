# Imaginary part of the Weyl coefficient in spectral coordinates

Let $m_b,u_b,U,\mu$ use the same regular-left-endpoint normalization, with $\mu$ the measure for forward kernel $s$. At every nonreal $z$ the imaginary part of the Weyl coefficient is given in spatial and spectral coordinates by

$$\frac{\operatorname{Im}m_b(z)}{\operatorname{Im}z}=\int_a^b |u_b(z,x)|^2 r(x)\,dx=\int_{\mathbb R}\frac{d\mu(\lambda)}{|\lambda-z|^2}.$$

In particular $\int (1+\lambda^2)^{-1}d\mu(\lambda)=\operatorname{Im}m_b(i)$, rather than a prescribed total mass for $\mu$.

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Spectral coordinate of the right Weyl solution](spectral-coordinate-of-the-right-weyl-solution.md): unitarity sends the squared spatial norm to the integral of the squared modulus of this spectral coordinate.

## Expansion

Attach the boundary Lagrange identity (9.4), right-end Wronskian cancellation for the separated realization, and conjugate-parameter symmetry (9.53) used in Lemma 9.14, pp. 235–236.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=248), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Lemma 9.14, (9.55)–(9.56), pp. 235–236; Corollary 9.16 and (9.61), p. 236, Theorem 9.17, (9.63), p. 237.
