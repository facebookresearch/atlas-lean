# Product at the roots for a common Chebyshev parameter

Let $k\in\mathbb C$. Put $R_0=1$ and $R_j=U_j+kU_{j-1}$ for $j\ge 1$, with $U_j$ the second-kind Chebyshev polynomials normalized by $U_0=1$ and $U_1=2X$. For $n\ge 2$ let $x_1,\ldots,x_n$ list the complex roots of $R_n$ with multiplicities. Then

$$
\prod_{i=1}^n R_{n-1}(x_i)=(-1)^{n(n-1)/2}.
$$

## Depends on

- [Adjacent combinations of second-kind Chebyshev polynomials](adjacent-second-kind-chebyshev-combinations.md)
- [Second-kind Chebyshev polynomials at integer indices](second-kind-chebyshev-recurrence.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../zeros-of-polynomials/card-roots-le-degree.md)

## Proof depends on

- [Degree of the second-kind Chebyshev polynomials](degree-of-second-kind-chebyshev-polynomials.md)
- [Leading coefficient of the second-kind Chebyshev polynomials](leading-coefficient-of-second-kind-chebyshev-polynomials.md)
- [Schur’s product for consecutive polynomials in a three-term recurrence](../schur-product-for-consecutive-polynomials.md)

## Sources

- Jemal Gishe and Mourad E. H. Ismail, [*Resultants of Chebyshev Polynomials*](https://doi.org/10.4171/ZAA/1368), *Zeitschrift für Analysis und ihre Anwendungen* **27** (2008), no. 4, 499–508, proof of Theorem 2.1, pp. 501–502, calculation of $\Delta_n$ using (2.1) and Theorem 1.1.
