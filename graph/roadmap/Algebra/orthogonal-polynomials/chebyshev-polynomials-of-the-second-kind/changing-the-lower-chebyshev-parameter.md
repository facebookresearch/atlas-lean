# Changing the parameter in the lower Chebyshev combination

For $u\in\mathbb C$ write $R_j(X;u)=U_j(X)+uU_{j-1}(X)$ for $j\ge 1$, with $U_j$ the second-kind Chebyshev polynomials starting at $1,2X$. For $h,k\in\mathbb C$ and $n\ge 2$ the following equality holds in $\mathbb C[X]$:

$$
\begin{aligned}
(1+2kX+k^2)R_{n-1}(X;h)
&=(1+2hX+hk)R_{n-1}(X;k)\\
&\quad +(k-h)R_n(X;k).
\end{aligned}
$$

## Depends on

- [Adjacent combinations of second-kind Chebyshev polynomials](adjacent-second-kind-chebyshev-combinations.md)
- [Second-kind Chebyshev polynomials at integer indices](second-kind-chebyshev-recurrence.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- Jemal Gishe and Mourad E. H. Ismail, [*Resultants of Chebyshev Polynomials*](https://doi.org/10.4171/ZAA/1368), *Zeitschrift für Analysis und ihre Anwendungen* **27** (2008), no. 4, 499–508, (2.2)–(2.3), p. 501, in polynomial form with the common denominator cleared.
