# Sine-cosine kernel of a three-dimensional energy cutoff

Let $H_0=-\Delta$ on $L^2(\mathbb R^3)$ with domain $H^2(\mathbb R^3)$. If $\lambda>0$, its spectral projection onto $[0,\lambda)$ has radial convolution kernel

$$K_\lambda(r)=\frac{\sin(r\sqrt\lambda)-r\sqrt\lambda\cos(r\sqrt\lambda)}{2\pi^2r^3}\qquad(r=|x-y|>0).$$

For $\lambda\le0$ the projection is zero.

## Depends on

- [Self-adjointness of the free Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order and exponent two in the stated dimension, componentwise for complex functions.

## Proof depends on

- [Radial Bessel kernel of a free spectral cutoff](radial-bessel-kernel-of-a-free-spectral-cutoff.md): the Bessel order in dimension three is three halves.
- [Bessel function of order three halves](bessel-function-of-order-three-halves.md): substitute the positive-argument formula at $z=r\sqrt{\lambda}$. For $\lambda>0$ and $r>0$, the prefactor in (7.64) becomes $(\sqrt{\lambda}/(2\pi r))^{3/2}\sqrt{2/(\pi z)}/z=1/(2\pi^2r^3)$ after factoring out $1/z$ from the trigonometric expression.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.5, second elementary case following (7.64), p. 204, with the cutoff (7.63); §7.3, (7.31)–(7.32), p. 198.
