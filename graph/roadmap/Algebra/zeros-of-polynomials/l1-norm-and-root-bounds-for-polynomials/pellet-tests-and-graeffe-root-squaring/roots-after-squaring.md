# The roots and leading coefficient after Graeffe iteration

Let $P\in\mathbb C[X]$ have degree $n\ge 2$, leading coefficient $b_n\ne 0$, and roots $z_1,\ldots,z_n\in\mathbb C$ listed with multiplicity. Write $G$ for the one-step Graeffe transform, including its degree-dependent sign. Set $P^{[0]}=P$ and define $P^{[k+1]}=G(P^{[k]})$ for every integer $k\ge 0$.

For every integer $N\ge 0$, the iterate $P^{[N]}$ has degree $n$ and satisfies

$$P^{[N]}(X)=b_n^{2^N}\prod_{j=1}^{n}\bigl(X-z_j^{2^N}\bigr).$$

Its leading coefficient is $b_n^{2^N}$. For each $w\in\mathbb C$, its root multiplicity at $w$ is the number of indices $j\in\{1,\ldots,n\}$ for which $z_j^{2^N}=w$, with multiplicity zero if there is no such index.

## Depends on

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Proof depends on

- [The first Graeffe iterate factors over the squared roots](graeffe-one-step-factorization.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Proof

For $N=0$, the formula is the factorization of $P$ over $\mathbb C$ with its roots repeated according to multiplicity. If it holds at $N=k$, the displayed product has degree $n$ because its scalar factor is nonzero and its $n$ linear factors are monic. Applying the one-step factorization to this polynomial squares $b_n^{2^k}$ and each listed $z_j^{2^k}$. Since $2\cdot 2^k=2^{k+1}$, this gives the formula at $N=k+1$. The product has one factor for each original index, so equal powered roots contribute all of their factors.

## Remarks

The cited version is an arXiv preprint.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/html/1509.06231v4) (2016), §1.1 for the root-list convention and §3.2, Theorem 3 (first assertion) and Algorithm 1 (output specification and lines 1–3), for the factorization and iteration.
