# Complex hyperbolic cotangent as a quotient

The complex hyperbolic cotangent is the function on $\{z\in\mathbb C:\sinh z\ne 0\}$ defined by

$$
\coth z=\frac{\cosh z}{\sinh z}.
$$

## Depends on

- [Complex hyperbolic sine](complex-hyperbolic-sine.md)
- [Complex hyperbolic cosine](complex-hyperbolic-cosine.md)

## Expansion

A good expansion starts by checking the quotient and its domain, the set where $\sinh z\ne0$, against Definition 3.4.6, p. 50, of the book cited below. It then describes this domain, that is, the zeros of $\sinh$, and relates the function to the [hyperbolic tangent](complex-hyperbolic-tangent.md).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Definition 3.4.6, p. 50 (not read; unverified).
- Mathlib, [`Complex.sinh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L48-L49) and [`Complex.cosh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L53-L54), for the denominator and the numerator.
