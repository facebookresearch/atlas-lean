# The root polynomial of a subspace power image

Let $p$ be prime, let $n,k\ge 1$, and let $K=\mathbb F_{p^k}$ be a subfield of $E=\mathbb F_{p^n}$. Let $U\subseteq E$ be a $K$-linear subspace of dimension $m\ge 1$. Let $v$ be a positive divisor of $p^k-1$, and write $U^v=\{u^v:u\in U\}$. Suppose $|U^v|>2$ and that the coefficients $a_0,\ldots,a_m\in E$ satisfy $\prod_{u\in U}(X-u)=\sum_{i=0}^{m}a_iX^{p^{ki}}$ in $E[X]$. Then

$$
\prod_{w\in U^v}(X-w)=\sum_{i=0}^{m}a_iX^{1+(p^{ki}-1)/v}.
$$

Each product takes one factor per distinct element of its indexing set.

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md)
- [The subfields of $\mathbb{F}_{p^n}$ correspond to the divisors of $n$](../subfields-correspond-to-divisors.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None.

## Sources

- Herivelto Borges and Lucas Reis, "Minimal value set polynomials", Advances in Mathematics 482, Part B (2025), article 110627, doi:10.1016/j.aim.2025.110627, arXiv:2508.07113v1, Lemma 4.2(i) proof, formula following Eq. (4), p. 8.
