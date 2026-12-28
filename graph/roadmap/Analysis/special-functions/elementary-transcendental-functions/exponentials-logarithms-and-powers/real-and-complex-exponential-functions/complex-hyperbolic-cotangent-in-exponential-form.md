# Exponential formula for the complex hyperbolic cotangent

For every $z\in\mathbb C$ with $\sinh z\ne 0$, one has $\exp(2z)-1\ne 0$ and

$$
\coth z=\frac{\exp(2z)+1}{\exp(2z)-1}.
$$

## Depends on

- [Complex hyperbolic cotangent as a quotient](complex-hyperbolic-cotangent-as-a-quotient.md)
- [Complex hyperbolic sine](complex-hyperbolic-sine.md)
- [Complex exponential in real coordinates](complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Complex hyperbolic cosine](complex-hyperbolic-cosine.md)
- [Addition law for the complex exponential](addition-law-for-the-complex-exponential.md)
- [Value of the complex exponential at zero](value-of-the-complex-exponential-at-zero.md)

## Expansion

A good expansion starts by checking whether the definition cited below gives this expression in $\exp(2z)$ and with which condition on $z$. The proof then
needs one step: the common factor of $\cosh z$ and $\sinh z$, and the fact that $\exp(2z)-1$ vanishes only where $\sinh z$ does.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Definition 3.4.6, p. 50 (not read; unverified).
- Mathlib, [`Complex.sinh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L48-L49) and [`Complex.cosh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L53-L54), for the exponential definitions of the two functions. The formula is derived here from them.
