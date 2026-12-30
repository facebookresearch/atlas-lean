# The value of the $L$-polynomial at $1$ is the class number

Let $F$ be the function field of
a curve over a finite field $K$ with $q$ elements (`IsCurveOver K F`), essentially of finite type
over $K$ and with field of constants $K$ (`ConstantsAreBase K F`), and let $A_n$ be the number of
effective divisors of $F$ of degree $n$. If a polynomial $L \in \mathbb{Z}[T]$ satisfies the
identity of power series

$$(1 - T)(1 - qT) \sum_{n \ge 0} A_n T^n = L(T),$$

then $L(1)$ is the class number of $F$, the order of the group `Pic0 K F` of divisor classes of
degree zero.

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Theorem 5.1.15.
