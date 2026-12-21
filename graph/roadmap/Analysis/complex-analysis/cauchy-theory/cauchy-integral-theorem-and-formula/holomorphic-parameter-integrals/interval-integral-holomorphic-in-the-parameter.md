# Holomorphic dependence after integration over a real interval

Let $U\subseteq\mathbb C$ be open. Suppose $\psi:U\times[0,1]\to\mathbb C$ is jointly continuous, and that $z\mapsto\psi(z,t)$ is holomorphic on $U$ for every fixed $t\in[0,1]$. Then the function

$$h(z)=\int_0^1\psi(z,t)\,dt$$

is holomorphic on $U$. No derivative in the integration variable $t$ is assumed.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Smoothness of fixed-interval integrals](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md): use only order zero on the real coordinate space of the complex parameter. Joint continuity gives continuity of the integral; no derivative in $t$ is needed.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): in the Morera proof, parametrize each triangle edge and swap its integral with the integral in $t$.
- [Cauchy–Riemann criterion for complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md): in the second proof the integral has zero barred derivative and is real differentiable.

## Related topics

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): a dominated-derivative formal alternative; Lebl uses the continuous-partials Leibniz rule.
- [Weierstrass convergence theorem for derivatives](../../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): an alternative way to establish continuity of slice derivatives; this is not the argument given in Proof B.

## Expansion

Attach the triangle form of Morera’s theorem and Cauchy–Goursat on each triangle, to apply after the parameter and contour integrals are interchanged (Lebl, §3.3).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §3.4.1, Lemma 3.4.1 and both proofs, pp. 81–82; §3.2, Theorem 3.2.9, p. 63 and §3.3, Theorem 3.3.5, p. 76. Proof A invokes Proposition B.2.1 and Theorem B.2.2 (p. 274). Proof B invokes joint continuity of the parameter partials, posed in Exercise 3.3.11 (p. 75), and the several-parameter Leibniz rule, posed in Exercise B.2.7 (p. 278), extending the one-parameter Theorem B.2.3 (p. 276); it concludes with Proposition 2.2.6 (p. 32).
