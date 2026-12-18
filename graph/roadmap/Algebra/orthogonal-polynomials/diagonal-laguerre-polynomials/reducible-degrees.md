# Reducible degrees for diagonal Laguerre polynomials

For a positive integer $m$ and a real parameter $\alpha$, define the generalized Laguerre polynomial by

$$L_m^{(\alpha)}(X)=\sum_{j=0}^{m}\frac{(m+\alpha)(m-1+\alpha)\cdots(j+1+\alpha)}{(m-j)!\,j!}(-X)^j,$$

with empty numerator product $1$ when $j=m$. Set $\alpha=m$. For a real cutoff $t\ge1$, let $E(t)$ count the positive integers $m\le t$ for which $L_m^{(m)}$ is reducible in $\mathbb Q[X]$. As $t\to\infty$,

$$E(t)=O\!\left(\exp\!\left(\frac{9\log(2t)}{\log\log(2t)}\right)\right).$$

Thus $L_m^{(m)}$ is irreducible over $\mathbb Q$ for almost all positive integers $m$. Moreover, for all but finitely many $m$, either $L_m^{(m)}$ is irreducible or it is the product in $\mathbb Q[X]$ of a linear polynomial and an irreducible polynomial of degree $m-1$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb R$ for the definition and $\mathbb Q$ for the factorization.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied in $\mathbb Q[X]$.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md), for the two logarithms in the counting bound.

## Proof depends on

- Filaseta–Williams, Theorem 2 (manuscript pp. 1–2): take $a_j=(-1)^j$. The coefficient of $X^j$ is then $(-1)^j\binom{2m}{m-j}/j!$. A reducible degree for this choice belongs to the exceptional set bounded there; the factorization alternative applies to this same choice.
- [Natural density via counts below a cutoff](../../../NumberTheory/additive-number-theory/natural-and-logarithmic-density/has-density-nat-iff.md), to pass from the sublinear bound for $E(t)$ to the almost-all assertion.

## Expansion

Specialize the weighted-polynomial estimate and factorization alternative in Theorem 2 of Filaseta–Williams to the diagonal Laguerre coefficients. The finite exceptional set for the factorization alternative is not an assertion that only finitely many degrees are reducible.

## Sources

- Michael Filaseta and Richard L. Williams, Jr., [*On the irreducibility of a certain class of Laguerre polynomials*](https://doi.org/10.1016/S0022-314X(02)00129-4), *Journal of Number Theory* **100** (2003), 229–250. Locators refer to the [20 September 2002 author manuscript](https://people.math.sc.edu/filaseta/papers/Laguerre0902.pdf): §1, opening definition and Theorem 1, printed p. 1; Theorem 2, printed pp. 1–2.
