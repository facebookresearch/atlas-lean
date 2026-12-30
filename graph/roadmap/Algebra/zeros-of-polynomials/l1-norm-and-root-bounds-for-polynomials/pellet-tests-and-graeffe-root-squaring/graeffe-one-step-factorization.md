# The first Graeffe iterate factors over the squared roots

Let $P\in\mathbb C[X]$ have degree $n\ge 2$, leading coefficient $b_n\ne 0$, and roots $z_1,\ldots,z_n\in\mathbb C$ listed with multiplicity. Its first Graeffe iterate $P^{[1]}$ satisfies

$$P^{[1]}(X)=b_n^2\prod_{j=1}^{n}\bigl(X-z_j^2\bigr).$$

In particular, it has degree $n$ and leading coefficient $b_n^2$. Distinct input indices contribute separate factors even if their squared roots coincide.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Proof depends on

- [Graeffe iteration after substituting the square of the variable](graeffe-product-under-square-substitution.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Proof

Factor $P(X)=b_n\prod_{j=1}^n(X-z_j)$. In $P(-X)$, extracting a minus sign from each linear factor gives $P(-X)=(-1)^n b_n\prod_{j=1}^n(X+z_j)$. The square-substitution identity therefore gives

$$P^{[1]}(X^2)=(-1)^nP(X)P(-X)=b_n^2\prod_{j=1}^{n}\bigl(X^2-z_j^2\bigr).$$

Substitution of $X^2$ for $X$ is injective on $\mathbb C[X]$: the distinct monomials $X^k$, for integers $k\ge 0$, map to distinct monomials $X^{2k}$. Thus the equality after substitution proves the stated factorization. The argument does not require any roots or their squares to be distinct.

## Remarks

The cited version is an arXiv preprint. The proof above derives the factorization directly from the defining identity.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/html/1509.06231v4) (2016), §3.2, Definition 2 and Theorem 3 (first assertion).
