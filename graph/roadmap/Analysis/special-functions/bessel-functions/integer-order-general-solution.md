# General solution of Bessel’s equation at integer order

Let $n\in\mathbb Z$. The first-kind function $J_n$ and the second-kind function $Y_n$ are linearly independent solutions of Bessel’s equation of order $n$ on the positive real axis. Its real solutions are precisely the functions

$$
y(x)=A J_n(x)+B Y_n(x),\qquad A,B\in\mathbb R.
$$

## Depends on

- [Bessel’s differential equation](bessel-differential-equation.md)
- [Bessel function of the first kind](bessel-j.md)
- [Bessel function of the second kind at integer order](integer-order-second-kind.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Independent Bessel solutions of opposite noninteger orders](noninteger-order-solution-pair.md): for each noninteger $p$, both first-kind functions solve the same equation of order $p$.

## Expansion

Attach superposition at fixed order and spanning by two independent solutions (§2.1, Theorems 2.1.1 and 2.1.3, pp. 79 and 81), and justify passage to the order-$n$ equation and independence of $J_n,Y_n$ as asserted in §7.3.3, p. 349.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.3.3, pp. 348–349, from the order-limit definition through the general solution at the top of p. 349. See also §2.1, Theorem 2.1.1, p. 79 (superposition), and Theorem 2.1.3, p. 81 (spanning).
