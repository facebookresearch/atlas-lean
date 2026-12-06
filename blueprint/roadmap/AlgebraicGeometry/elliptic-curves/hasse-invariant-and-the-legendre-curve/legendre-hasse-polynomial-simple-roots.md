# The Legendre Hasse polynomial has simple roots

Let $p$ be an odd prime. The polynomial $H_p$ has exactly $(p-1)/2$ roots in $\overline{\mathbb F}_p$, each simple and distinct from $0$ and $1$. Consequently there are exactly $(p-1)/2$ geometric Legendre parameters of supersingular curves. This counts parameters, not isomorphism classes of curves.

## Proof sketch

One has $H_p(0)=1$ and, by Vandermonde's identity, $H_p(1)=\binom{p-1}{(p-1)/2}=(-1)^{(p-1)/2}$ in $\mathbb F_p$. Suppose a root $\lambda$ had multiplicity $e\ge2$. Since $e\le (p-1)/2<p$, the term of order $e-2$ in $4t(1-t)H_p''$ at $\lambda$ is nonzero: its coefficient includes the nonzero factors $4\lambda(1-\lambda)e(e-1)$. The other two terms of the differential equation have order at least $e-1$, a contradiction. The polynomial is monic of degree $(p-1)/2$, so there are exactly that many roots in the algebraic closure. The Legendre criterion identifies these roots with the stated parameters.

## Depends on

- [The binomial formula for the Legendre Hasse coefficient](legendre-hasse-coefficient-binomial-formula.md)
- [Legendre curve](legendre-curve.md)
- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)

## Proof depends on

- [The differential equation of the Legendre Hasse polynomial](legendre-hasse-polynomial-differential-equation.md)

## Sources

- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), [published book](https://doi.org/10.1007/978-0-387-09494-6), Theorem V.4.1(b)–(c), pp. 148–151, especially the proof before the count of j-invariants.
