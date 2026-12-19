# Holomorphic dependence after integration over a real interval

Let $U\subseteq\mathbb C$ be open. Suppose $\psi:U\times[0,1]\to\mathbb C$ is jointly continuous, and that $z\mapsto\psi(z,t)$ is holomorphic on $U$ for every fixed $t\in[0,1]$. Then the function

$$h(z)=\int_0^1\psi(z,t)\,dt$$

is holomorphic on $U$. No derivative in the integration variable $t$ is assumed.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Integrating a one-form on a segment](integrating-a-one-form-on-a-segment.md)
- [Segment additivity for a one-form with symmetric derivative](segment-additivity-for-a-one-form-with-symmetric-derivative.md)
- [Morera’s test on filled triangles](morera-test-on-filled-triangles.md)
- [Smoothness of fixed-interval integrals](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md): use only order zero on the real coordinate space of the complex parameter. Joint continuity gives continuity of the integral; no derivative in $t$ is needed.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): in the Morera proof, parametrize each triangle edge and swap its integral with the integral in $t$.
- [A segment is piecewise continuously differentiable](../../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-segment.md): use the three directed edges of a filled triangle.

## Related topics

- [Cauchy–Riemann criterion for complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md): an alternative in Proof B, using joint continuity of the slice derivatives and the continuous-partials Leibniz rule.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): a dominated-derivative formal alternative; Lebl uses the continuous-partials Leibniz rule.
- [Weierstrass convergence theorem for derivatives](../../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): an alternative way to establish continuity of slice derivatives; this is not the argument given in Proof B.
- [Morera's theorem for closed paths](../morera-theorem.md): this test assumes zero integrals over all closed piecewise smooth paths in a region, not just the triangle boundaries.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §3.4.1, [Lemma 3.4.1 and Proofs A and B, pp. 81–82](https://www.jirka.org/ca/ca.pdf#page=81) (holomorphy of the interval integral).
- Proof A: §3.2, Theorem 3.2.9, pp. 63–65 (Cauchy–Goursat on a filled triangle); §3.3, Theorem 3.3.5, p. 76 (Morera); Appendix B, Proposition B.2.1 and Theorem B.2.2, p. 274 (continuity and Fubini for real functions on rectangles).
- Proof B: Exercise 3.3.11, p. 75 (joint continuity of the parameter partials, posed for an open interval in $t$); Theorem B.2.3, p. 276 (one-parameter Leibniz rule) and Exercise B.2.7, p. 278 (several parameters); Proposition 2.2.6, p. 32 (Cauchy–Riemann criterion).
