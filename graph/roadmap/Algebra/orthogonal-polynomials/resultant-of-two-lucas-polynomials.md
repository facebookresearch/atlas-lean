# Resultant of two Lucas polynomials

Let $L_0=2$, $L_1=x$ and $L_{j+2}=xL_{j+1}+L_j$ for $j\ge 0$ in $\mathbb Q[x]$.
For positive integers $m,n$ put $d=\gcd(m,n)$ and write $\nu_2(k)$ for the exponent of $2$
in a positive integer $k$. The signed Sylvester resultant at the actual degrees is

$$
\operatorname{Res}(L_m,L_n)=
\begin{cases}
0 & \nu_2(m)=\nu_2(n),\\
2^d & \nu_2(m)\ne\nu_2(n).
\end{cases}
$$

In particular the first case includes equal indices.

## Depends on

- [Generalized Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md), with initial pair $2,x$ and recurrence coefficients $x,1$, viewed over $\mathbb Q$.
- [The $p$-adic valuation of an integer](../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), at $p=2$.
- [Resultant as a Sylvester determinant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Proof depends on

- [Coprimality of Fibonacci and Lucas polynomials](coprimality-of-fibonacci-and-lucas-polynomials.md), for the zero case.
- [Signed index reduction](signed-index-reduction-for-polynomial-resultants.md), with the constant $L_0=2$ at the end of the nonvanishing case.
- [Interchanging the polynomials in a resultant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/interchanging-the-polynomials-in-a-resultant.md)

## Sources

- [Fibonacci and Lucas resultants](README.md#fibonacci-and-lucas-resultants), Lucas–Lucas row.
