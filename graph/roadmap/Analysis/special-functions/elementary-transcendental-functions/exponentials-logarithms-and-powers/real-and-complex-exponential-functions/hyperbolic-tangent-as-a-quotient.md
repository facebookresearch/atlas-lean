# Complex hyperbolic tangent as a quotient

For every $z\in\mathbb C$, the hyperbolic tangent is defined by

$$
\tanh z=\frac{\sinh z}{\cosh z}.
$$

Here division by zero gives zero, so the definition assigns $\tanh z=0$ whenever $\cosh z=0$.

## Sources

- Mathlib, [`Complex.tanh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L58-L59), for the quotient with total division.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Definition 3.4.6, p. 50, for the quotient where $\cosh z\ne0$ (not read; unverified).

## Related topics

- [Complex hyperbolic sine](complex-hyperbolic-sine.md)
- [Complex hyperbolic cosine](complex-hyperbolic-cosine.md)
- [Complex hyperbolic tangent](complex-hyperbolic-tangent.md): the formula in terms of $\exp(2z)$ assumes $\cosh z\ne0$.
