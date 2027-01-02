# Resultant of two Fibonacci polynomials

Let $F_0=0$, $F_1=1$ and $F_{j+2}=xF_{j+1}+F_j$ for $j\ge 0$ in $\mathbb Q[x]$.
For positive integers $m,n$ put $d=\gcd(m,n)$. The signed Sylvester resultant at the
actual degrees is

$$
\operatorname{Res}(F_m,F_n)=
\begin{cases}
1 & d=1,\\
0 & d>1.
\end{cases}
$$

This includes either index equal to $1$, even when both arguments are constant.

## Depends on

- [Generalized Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md), with initial pair $0,1$ and recurrence coefficients $x,1$, viewed over $\mathbb Q$.
- [Resultant as a Sylvester determinant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Proof depends on

- [Coprimality of Fibonacci and Lucas polynomials](coprimality-of-fibonacci-and-lucas-polynomials.md), for the zero case.
- [Signed index reduction](signed-index-reduction-for-polynomial-resultants.md), reducing the larger index by even multiples of the smaller one.
- [Interchanging the polynomials in a resultant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/interchanging-the-polynomials-in-a-resultant.md)

## Sources

- [Fibonacci and Lucas resultants](README.md#fibonacci-and-lucas-resultants), Fibonacci–Fibonacci row.
