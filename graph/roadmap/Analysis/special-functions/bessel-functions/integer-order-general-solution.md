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

- [Independent Bessel solutions of opposite noninteger orders](noninteger-order-solution-pair.md): the first-kind solutions enter the combination whose limit defines $Y_n$.

## Expansion

Justify the order limit in the differential equation and the asserted independence of $J_n,Y_n$ in Lebl, §7.3.3, p. 349, and attach the spanning result for two independent solutions in §2.1, Theorem 2.1.3, p. 81.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.3.3, pp. 348–349, from the order-limit definition through the general solution at the top of p. 349.
