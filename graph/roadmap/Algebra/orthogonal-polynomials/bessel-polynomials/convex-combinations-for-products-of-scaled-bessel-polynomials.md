# Products of scaled Bessel polynomials as convex combinations

For each integer $n\ge 0$, use the Bessel polynomial in the normalization of Berg and Vignat:

$$
q_n(u)=\sum_{r=0}^{n}\frac{2^r n!\,(2n-r)!}{(2n)!\,(n-r)!\,r!}\,u^r.
$$

Here $q_n(0)=1$. This is not the classical $y_n$ normalization: for instance, $q_2(u)=1+u+u^2/3$, whereas $y_2(u)=1+3u+3u^2$.

Let $k\ge 2$ be an integer. Choose nonnegative integers $n_1,\ldots,n_k$ and strictly positive real numbers $a_1,\ldots,a_k$ with $\sum_{i=1}^k a_i=1$. Set $\ell=\min_{1\le i\le k}n_i$ and $L=\sum_{i=1}^k n_i$. There are real numbers $\beta_\ell,\ldots,\beta_L$, all nonnegative and with sum $1$, such that for every $u\in\mathbb R$,

$$
\prod_{i=1}^{k} q_{n_i}(a_i u)=\sum_{j=\ell}^{L}\beta_j q_j(u).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over the real numbers, for the scaled arguments and the polynomial identity.
- [Weight vectors of the standard simplex](../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/mem-range-weights-iff.md), for the output weights $\beta_j$. The input weights $a_i$ must be strictly positive.

## Proof depends on

- Berg–Vignat, (9) and Theorem 2.4 (arXiv v1, pp. 2 and 4), give the two-factor expansion with nonnegative coefficients. Section 3.5 (p. 13) applies it after normalizing the first $k-1$ input weights by their sum $1-a_k$.
- [Two scaled Bessel polynomials as a convex combination](two-scaled-bessel-polynomials-as-a-convex-combination.md)

## Expansion


Use the two-factor convex expansion as the base case and to multiply each term of the partial expansion by the last factor. The remaining step is to formalize the induction of Berg–Vignat, §3.5, p. 13: divide the first $k-1$ input weights by $1-a_k$ as in (27), then regroup the resulting double sum over $\ell\le i\le L$, tracking nonnegativity and the unit sum of the output weights.

## Related results

- [Bessel polynomial](bessel-polynomial.md) defines the classical $y_n$, and [The second Bessel polynomial](bessel-polynomial-two.md) gives the degree-two value used to distinguish the two conventions.

## Sources

- Christian Berg and Christophe Vignat, [*Linearization coefficients of Bessel polynomials and properties of Student $t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27** (2008), no. 1, 15–32. Locators refer to [arXiv:math/0506458v1](https://arxiv.org/pdf/math/0506458v1), titled *Linearization coefficients of Bessel polynomials*: (1)–(2), p. 1, for the normalization; Theorem 2.6, (12), p. 5, for the product; §3.5, p. 13, for the proof.
