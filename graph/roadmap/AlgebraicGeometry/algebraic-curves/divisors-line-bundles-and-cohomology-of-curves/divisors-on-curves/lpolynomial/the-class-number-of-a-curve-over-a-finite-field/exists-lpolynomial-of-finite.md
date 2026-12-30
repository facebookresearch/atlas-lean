# The $L$-polynomial of a curve over a finite field

Let $F$ be the function field of a curve
over a finite field $K$ with $q$ elements (`IsCurveOver K F`), essentially of finite type over $K$
and with field of constants $K$ (`ConstantsAreBase K F`), and assume that some divisor of $F$ has
degree one. Let $g$ be the genus of $F$ (`genusFF K F`), $h$ its class number, the order of the
group `Pic0 K F` of divisor classes of degree zero, and $A_n$ the number of effective divisors of
degree $n$. Then there is a polynomial $L = \sum_i a_i T^i \in \mathbb{Z}[T]$ of degree at most $2g$
with

$$(1 - T)(1 - qT) \sum_{n \ge 0} A_n T^n = L(T),$$

with $a_0 = 1$ and $L(1) = h$, and with $a_{2g - i}\, q^i = q^g a_i$ for $0 \le i \le 2g$.

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Theorem 5.1.15.
