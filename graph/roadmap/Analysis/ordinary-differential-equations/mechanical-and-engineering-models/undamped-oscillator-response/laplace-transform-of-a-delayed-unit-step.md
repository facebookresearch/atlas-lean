# Laplace transform of a delayed unit step

For $a \ge 0$ let $u_a$ be the unit step delayed by $a$, the [indicator function](../../../../Algebra/algebraic-identities/indicator-one.md) of $[a, \infty)$: it is $0$ for $t < a$ and $1$ for $t \ge a$. For every real $s > 0$ the one-sided [Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/has-laplace.md) of $u_a$, viewed as a complex-valued function, converges at $s$, and

$$
\mathcal{L}\{u_a\}(s) = \frac{e^{-as}}{s}.
$$

## Depends on

- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Laplace transform with a given value](../../../harmonic-analysis/integral-transforms/laplace-transform/has-laplace.md)

## Proof depends on

- [Time delay in the one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/time-delays/second-shifting-property.md): the delayed step is the constant $1$ delayed by $a$
- [Laplace transforms of a constant and of a cosine](laplace-transforms-of-a-constant-and-a-cosine.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), dual-licensed CC BY-NC-SA 4.0 and CC BY-SA 4.0, read under CC BY-SA 4.0: §6.1.1, Example 6.1.4, pp. 294–295, and the last entry of Table 6.1, p. 295.
