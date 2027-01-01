# Arakelov’s theorem on the normalized Green function

Let $X$ be a compact connected Riemann surface of genus $g\ge 1$, and
$\mu$ its Arakelov $(1,1)$-form. There is exactly one function
$G:X\times X\to\mathbb R_{\ge 0}$, zero on the diagonal, with the
following properties for each $P\in X$:

1. On $X\setminus\{P\}$, $G(P,\cdot)$ is positive and its logarithm is smooth.
2. For a holomorphic coordinate $z$ centered at $P$, the difference
   $\log G(P,Q)-\log|z(Q)|$ extends smoothly across $Q=P$.
3. In the second variable, $\partial_Q\bar\partial_Q\log(G(P,Q)^2)=2\pi i\,\mu(Q)$ for $Q\ne P$.
4. The logarithm has mean zero: $\int_{X\setminus\{P\}}\log G(P,Q)\,\mu(Q)=0$.

This $G$ is the Arakelov–Green function in multiplicative notation.

## Depends on

- [Genus of a compact Riemann surface](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)
- [The Arakelov $(1,1)$-form](arakelov-form.md)
- [The conformal Laplacian on functions and currents](conformal-laplacian-on-currents.md), for the differential operators

## Proof depends on

- [The normalized Green potential of a point](green-potential-of-a-point.md)
- [The logarithmic pole of the Green potential](logarithmic-pole-of-the-green-potential.md)
- [Green potentials differ by a constant before normalization](green-potentials-up-to-a-constant.md)

## Sources

- R. de Jong, [*Arakelov invariants of Riemann surfaces*](https://doi.org/10.4171/dm/190), Documenta Mathematica 10 (2005), Theorem 1.1 (attributed there to Arakelov) and the norm of the canonical section immediately below it, p. 312.
- P. Bruin, [*Green functions on Riemann surfaces and an application to Arakelov theory*](https://www.math.leidenuniv.nl/~pbruin/scriptie.pdf), Leiden MSc thesis (2006), §2, pp. 9-13 and §5, p. 26, for the additive convention.
