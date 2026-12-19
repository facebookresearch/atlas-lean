# Complex hyperbolic tangent

For a complex number $z$ with $\cosh z\ne0$, define the hyperbolic tangent by

$$
\tanh z=\frac{\sinh z}{\cosh z}=\frac{\exp(2z)-1}{\exp(2z)+1}.
$$

## Depends on

- [Complex exponential in real coordinates](complex-exponential-in-real-coordinates.md)
- [Complex hyperbolic sine](complex-hyperbolic-sine.md)
- [Complex hyperbolic cosine](complex-hyperbolic-cosine.md)

## Proof depends on

- [Addition law for the complex exponential](addition-law-for-the-complex-exponential.md)
- [Reciprocal of the complex exponential](reciprocal-of-the-complex-exponential.md)
- [Value of the complex exponential at zero](value-of-the-complex-exponential-at-zero.md)

## Expansion

Mathlib’s `Complex.tanh` defines the quotient of hyperbolic sine by hyperbolic cosine. Supply a source for its displayed expression in $e^{2z}$ on the domain $\cosh z\ne0$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Definition 3.4.6, p. 50.
- Mathlib, [`Complex.tanh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L58-L59), for the quotient of hyperbolic sine by hyperbolic cosine on the stated domain.
