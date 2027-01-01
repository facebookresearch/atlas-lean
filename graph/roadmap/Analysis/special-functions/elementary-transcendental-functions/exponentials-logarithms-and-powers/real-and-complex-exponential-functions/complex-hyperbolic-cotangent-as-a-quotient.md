# Complex hyperbolic cotangent as a quotient

The complex hyperbolic cotangent is the function on $\{z\in\mathbb C:\sinh z\ne 0\}$ defined by

$$
\coth z=\frac{\cosh z}{\sinh z}.
$$

## Depends on

- [Complex hyperbolic sine](complex-hyperbolic-sine.md)
- [Complex hyperbolic cosine](complex-hyperbolic-cosine.md)

## Remarks

The points left out of the domain are the [zeros of $\sinh$](zeros-of-the-complex-hyperbolic-sine.md), $z=k\pi i$ with $k\in\mathbb Z$.

Where both $\sinh z\ne0$ and $\cosh z\ne0$, $\coth z$ is the reciprocal of the [hyperbolic tangent](complex-hyperbolic-tangent.md): $\coth z=1/\tanh z$. At a zero of $\cosh$ the tangent is not defined, while the quotient above is, and $\coth z=0$ there.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Definition 3.4.6, p. 50 (not read; unverified).
- Mathlib, [`Complex.sinh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L48-L49) and [`Complex.cosh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L53-L54), for the denominator and the numerator.
- NIST Digital Library of Mathematical Functions, release 1.2.9 of 2026-12-15, §4.28, <https://dlmf.nist.gov/4.28>: (4.28.7), $\coth z=1/\tanh z$, for the reciprocal, and "Periodicity and Zeros", for the zeros of $\sinh$ and $\cosh$. The quotient $\cosh z/\sinh z$ follows from (4.28.13), $\cot(iz)=-i\coth z$, with (4.28.8) and (4.28.9) for $\sin(iz)$ and $\cos(iz)$, and §4.14, (4.14.7), $\cot z=\cos z/\sin z$, <https://dlmf.nist.gov/4.14>.
