# Holomorphic dependence after integration over a real interval

Let $U\subseteq\mathbb C$ be open. Suppose $\psi:U\times[0,1]\to\mathbb C$ is jointly continuous, and that $z\mapsto\psi(z,t)$ is holomorphic on $U$ for every fixed $t\in[0,1]$. Then the function

$$h(z)=\int_0^1\psi(z,t)\,dt$$

is holomorphic on $U$. No derivative in the integration variable $t$ is assumed.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Smoothness of fixed-interval integrals](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md): use only order zero on the real coordinate space of the complex parameter. Joint continuity gives continuity of the integral; no derivative in $t$ is needed.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): in the Morera proof, parametrize each triangle edge and swap its integral with the integral in $t$.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the second proof interchanges real parameter differentiation and integration once joint continuity of the partial derivatives has supplied a local bound.
- [Weierstrass convergence theorem for derivatives](../../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): as $t_j\to t_0$ in $[0,1]$, joint continuity gives locally uniform convergence of the holomorphic slices to the slice at $t_0$. Their parameter derivatives converge locally uniformly as well, giving the joint continuity used in the differentiation proof.
- [Cauchy–Riemann criterion for complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md): in the second proof the integral has zero barred derivative and is real differentiable.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §3.4.1, Lemma 3.4.1 and both proofs, pp. 81–82; §3.2, Theorem 3.2.9, p. 63 and §3.3, Theorem 3.3.5, p. 76. For the continuity and differentiation inputs, see Exercise 3.3.11, p. 75, Proposition B.2.1 and Theorem B.2.2, p. 274, and Theorem B.2.3, p. 276.
