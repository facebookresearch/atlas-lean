# The binomial formula for the Legendre Hasse coefficient

For an odd prime $p$ put $m=(p-1)/2$ and $H_p(t)=\sum_{i=0}^m\binom mi^2 t^i$ in $\mathbb F_p[t]$. Over any field of characteristic $p$, for the Legendre Weierstrass model $W_t:y^2=x(x-1)(x-t)$,

$$W_t.\mathrm{hasseInvariant}(p)=(-1)^m H_p(t).$$

For $t\ne0,1$ over $\overline{\mathbb F}_p$, the elliptic curve $W_t$ is supersingular exactly when $H_p(t)=0$.

## Proof sketch

The coefficient of $x^{p-1}$ in $\big(x(x-1)(x-t)\big)^m$ is the coefficient of $x^m$ in $(x-1)^m(x-t)^m$. Pair complementary exponents in the binomial expansions; all terms have sign $(-1)^m$ and the corresponding binomial coefficients agree. The two-torsion polynomial of this Weierstrass model is four times the monic cubic, so the normalization of the graph's Hasse coefficient multiplies that expansion by $4^m=2^{p-1}=1$. For the last claim descend the parameter to a finite field and apply the Hasse criterion there for geometric supersingularity.

## Depends on

- [Legendre curve](legendre-curve.md)
- [Hasse coefficient of a Weierstrass curve](hasse-invariant.md)
- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)

## Proof depends on

- [The odd-characteristic Hasse coefficient criterion](odd-characteristic-hasse-coefficient-criterion.md)

## Sources

- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), [published book](https://doi.org/10.1007/978-0-387-09494-6), Theorem V.4.1(a)–(b) and proof, pp. 148–150.
