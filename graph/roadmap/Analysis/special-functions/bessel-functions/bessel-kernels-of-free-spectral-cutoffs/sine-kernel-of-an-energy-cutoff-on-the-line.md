# Sine kernel of an energy cutoff on the line

Take $H_0=-d^2/dx^2$ on $L^2(\mathbb R)$ with domain $H^2(\mathbb R)$. For $\lambda>0$ the spectral projection onto energies in $[0,\lambda)$ has radial convolution kernel

$$K_\lambda(r)=\frac{\sin(r\sqrt\lambda)}{\pi r}\qquad(r>0).$$

Here $r=|x-y|$ is the distance between output and input points. For $\lambda\le0$ the cutoff is zero.

## Depends on

- [Self-adjointness of the free Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order and exponent two in the stated dimension, componentwise for complex functions.

## Proof depends on

- [Radial Bessel kernel of a free spectral cutoff](radial-bessel-kernel-of-a-free-spectral-cutoff.md): the Bessel order in dimension one is one half.

## Expansion

Attach the elementary order-one-half Bessel evaluation used to specialize (7.64) to dimension one on p. 204.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.5, first elementary case following (7.64), p. 204, with the projection convention in (7.63); §7.3, (7.31)–(7.32), p. 198.
