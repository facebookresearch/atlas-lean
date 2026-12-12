# Complex hyperbolic cotangent

Where $z\in\mathbb C$ satisfies $\sinh z\ne0$, the hyperbolic cotangent is given by

$$
\coth z=\frac{\cosh z}{\sinh z}=\frac{\exp(2z)+1}{\exp(2z)-1}.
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

Mathlib’s `Complex.cosh` and `Complex.sinh` give the two terms of the quotient. Supply a source that identifies their ratio as hyperbolic cotangent and gives its displayed expression in $e^{2z}$ for $\sinh z\ne0$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Definition 3.4.6, p. 50.
- Mathlib, [`Complex.cosh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L53-L54) and [`Complex.sinh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L48-L49), for the numerator and denominator of the hyperbolic quotient.
