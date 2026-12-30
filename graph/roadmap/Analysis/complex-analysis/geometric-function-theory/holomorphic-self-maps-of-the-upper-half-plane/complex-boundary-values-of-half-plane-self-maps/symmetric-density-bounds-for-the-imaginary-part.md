# Symmetric density bounds for the imaginary part of a Herglotz function

Let $F$ be a holomorphic self-map of the upper half-plane with real-line representing data $(a,b,\mu)$. Use the normalization

$$
F(z)=a+bz+\int_{\mathbb R}\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t)
\qquad (\operatorname{Im}z>0),
$$

where $a\in\mathbb R$, $b\ge0$ and $\mu$ is a positive Borel measure on $\mathbb R$ with $\int_{\mathbb R}(1+t^2)^{-1}\,d\mu(t)<\infty$. Its total mass need not be finite.

For $x\in\mathbb R$ and $r>0$, put

$$
q_x(r)=\frac{\mu((x-r,x+r))}{2r}.
$$

At every $x\in\mathbb R$ the following inequalities hold in $[0,+\infty]$:

$$
\liminf_{r\downarrow0}q_x(r)
\le \liminf_{y\downarrow0}\frac{\operatorname{Im}F(x+iy)}{\pi}
\le \limsup_{y\downarrow0}\frac{\operatorname{Im}F(x+iy)}{\pi}
\le \limsup_{r\downarrow0}q_x(r).
$$

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](../imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the denominator is the length of the open interval.
- [Complete lattice](../../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): the lower and upper limits use infima and suprema in the extended nonnegative reals.

## Proof depends on

- [Passing a continuous linear map through a Bochner integral](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): the imaginary part of the compensated integral.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the radial derivative of the Poisson kernel.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): integration over the radius and the point of the representing measure.
- [Interval mass of the Poisson kernel at small height](../boundary-recovery-of-herglotz-measures/interval-mass-of-the-poisson-kernel-at-small-height.md): the normalization on a fixed interval centered at $x$.
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): comparison of local masses and control of the tail by the weighted mass.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=137), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.26, (3.109), pp. 125–126; [Theorem 3.20, (3.94)–(3.96), p. 121](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133) for the normalization and weighted mass; [§A.10, (A.72)–(A.73), p. 334](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=346) for the densities.
