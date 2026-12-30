# Resultant of a Lucas polynomial and a Fibonacci polynomial

In $\mathbb Q[x]$ let $F_0=0$, $F_1=1$, $L_0=2$ and $L_1=x$. Both families satisfy
$P_{j+2}=xP_{j+1}+P_j$ for $j\ge 0$. For positive integers $m,n$ put $d=\gcd(m,n)$
and write $\nu_2(k)$ for the exponent of $2$ in a positive integer $k$.

The signed Sylvester resultant at the actual degrees, with the Lucas polynomial of index $n$
first and the Fibonacci polynomial of index $m$ second, is

$$
\operatorname{Res}(L_n,F_m)=
\begin{cases}
0 & \nu_2(n)<\nu_2(m),\\
2^{d-1} & \nu_2(n)\ge\nu_2(m).
\end{cases}
$$

In particular $m=1$ gives $1$, and $m=n$ gives $2^{n-1}$.

## Depends on

- [Generalized Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md), with coefficients $x,1$ and the two initial pairs above, viewed over $\mathbb Q$.
- [The $p$-adic valuation of an integer](../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), at $p=2$.
- [Resultant as a Sylvester determinant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Proof depends on

- [Coprimality of Fibonacci and Lucas polynomials](coprimality-of-fibonacci-and-lucas-polynomials.md), for the directional zero test.
- [Signed index reduction](signed-index-reduction-for-polynomial-resultants.md), retaining the family attached to each index.
- [Interchanging the polynomials in a resultant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/interchanging-the-polynomials-in-a-resultant.md)
- [Resultant of two Fibonacci polynomials](resultant-of-two-fibonacci-polynomials.md), at consecutive positive indices for the equal-index case with $n>1$.
- [The resultant as a product of evaluations](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md)

## Sources

- [Fibonacci and Lucas resultants](README.md#fibonacci-and-lucas-resultants), Lucas–Fibonacci row.
