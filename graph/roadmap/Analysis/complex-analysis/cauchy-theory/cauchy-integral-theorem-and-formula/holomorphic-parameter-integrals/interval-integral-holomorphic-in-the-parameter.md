# Holomorphic dependence after integration over a real interval

Let $U\subseteq\mathbb C$ be open. Suppose $\psi:U\times[0,1]\to\mathbb C$ is jointly continuous, and that $z\mapsto\psi(z,t)$ is holomorphic on $U$ for every fixed $t\in[0,1]$. Then the function

$$h(z)=\int_0^1\psi(z,t)\,dt$$

is holomorphic on $U$. No derivative in the integration variable $t$ is assumed.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on a compact parameter neighborhood times the interval, continuity gives a uniform bound and gives continuity of the integrated function.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): in the Morera proof, parametrize each triangle edge and swap its integral with the integral in $t$.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the second proof interchanges real parameter differentiation and integration once joint continuity of the partial derivatives has supplied a local bound.
- [Cauchy–Riemann criterion for complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md): in the second proof the integral has zero barred derivative and is real differentiable.

## Expansion

Attach the triangle form of Cauchy–Goursat and Morera used in the first proof, or the joint continuity of the coordinate derivatives assigned in Exercise 3.3.11 and used in the second proof of Lemma 3.4.1, pp. 81–82.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §3.4.1, Lemma 3.4.1 and both proofs, pp. 81–82; §3.2, Theorem 3.2.9, p. 63 and §3.3, Theorem 3.3.5, p. 76.
