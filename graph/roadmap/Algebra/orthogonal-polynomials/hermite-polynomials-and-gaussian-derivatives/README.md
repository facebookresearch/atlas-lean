# Hermite polynomials and Gaussian derivatives

The probabilists’ Hermite polynomials $\mathrm{He}_n\in\mathbb Z[X]$ are defined starting with $\mathrm{He}_0=1$. For each $n\ge 0$, take the formal derivative of the current polynomial and set

$$\mathrm{He}_{n+1}=X\mathrm{He}_n-\mathrm{He}_n'.$$

Here multiplication by $X$ and differentiation both act on $\mathrm{He}_n$; the derivative is not taken after multiplying by $X$.

## Idea

For a monomial $X^j$, the multiplication term has exponent $j+1$ and a nonzero derivative term has exponent $j-1$. Both therefore switch parity, while only multiplication supplies the next leading term. For $g(x)=e^{-x^2/2}$ one has $g'= -xg$, so differentiating $p(x)g(x)$ replaces $p$ by $p'-xp$. This accounts for the alternating sign when the successive derivatives of $g$ are expressed using the Hermite polynomials.

Related reading: [Derivative of the Gaussian](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-gaussian.md), [Hermite expansion of the Gaussian likelihood ratio](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/hermite-expansion-of-likelihood-ratio.md).

## Statements

- [The probabilists’ Hermite polynomials](probabilists-hermite.md)
- [Degree of the probabilists’ Hermite polynomial](degree.md)
- [Monicity of the probabilists’ Hermite polynomials](monicity.md)
- [The constant coefficient in the next Hermite polynomial](constant-coefficient-step.md)
- [The positive-degree coefficients in the next Hermite polynomial](positive-coefficient-step.md)
- [All coefficients of the probabilists’ Hermite polynomials](coefficient-formula.md)
- [Every derivative of the standard Gaussian has a Hermite polynomial factor](gaussian-derivative.md)

## Sources

- Keith Y. Patarroyo, [*A digression on Hermite polynomials*](https://arxiv.org/pdf/1901.01648v1), arXiv:1901.01648v1 (7 January 2019), §1.1, Definition 1 and Note 1, p. 2; §1.3, (3), p. 4; §2.1, Lemma 3, p. 6; §2.2, (10), p. 8.
