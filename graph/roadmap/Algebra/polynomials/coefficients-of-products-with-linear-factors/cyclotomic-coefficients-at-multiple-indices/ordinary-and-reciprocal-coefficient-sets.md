# Ordinary and reciprocal cyclotomic coefficient sets

For a positive integer $N$, let $\Phi_N(X)$ be the cyclotomic polynomial whose roots are the primitive $N$-th roots of unity. For integers $k\ge0$ write

$$
a(N,k)=[X^k]\Phi_N(X),\qquad c(N,k)=[X^k]\frac{1}{\Phi_N(X)}.
$$

Take $a(N,k)=0$ above the degree. The reciprocal is the formal power series at zero whose product with $\Phi_N(X)$ is $1$, not the polynomial $(X^N-1)/\Phi_N(X)$.

For each positive integer $m$, define two sets, with integer indices:

$$
S(m)=\{a(mn,k):n\ge1,\ k\ge0\},\qquad R(m)=\{c(mn,k):n\ge1,\ k\ge0\}.
$$

## Depends on

- [Modified cyclotomic polynomial over an integral domain](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md) over $\mathbb C$, with $N\ge1$.
- [The cyclotomic polynomial $\Phi_n$ is monic of degree $\varphi(n)$ with integer coefficients](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md), so that $\Phi_N\in\mathbb Z[X]$; its constant term is $\pm1$.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) for the coefficients over $\mathbb Z$.
- [Units of the power series ring](../../../../RingTheory/formal-power-series/units-order-and-completion/unit-criterion.md) for the inverse in $\mathbb Z[[X]]$.

## Sources

- Chun-Gang Ji, Wei-Ping Li and Pieter Moree, [*Values of coefficients of cyclotomic polynomials II*](https://arxiv.org/pdf/0711.4898v1), arXiv:0711.4898v1, §1, coefficient conventions and the sets in Theorem 1, p. 1, and the expansion in Lemma 1, p. 2. The [arXiv record](https://arxiv.org/abs/0711.4898v1) gives the journal reference *Discrete Math.* **309** (2009), 1720–1723.
