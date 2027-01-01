# The weighted irreducibility criterion for an interior coefficient

Let $n\ge 2$ be an integer and let $f(X)=\sum_{k=0}^n a_kX^{d_k}$, where $a_0,\ldots,a_n$ are nonzero integers and $0=d_0<d_1<\cdots<d_n$ are integer exponents. Suppose that $f(m)=pq$ for an integer $m$, a positive prime $p$, and a nonzero integer $q$.

Suppose there are an index $j\in\{1,\ldots,n-1\}$ and positive real numbers $\mu_0,\ldots,\mu_n$ such that $\sum_{\substack{0\le k\le n\\k\ne j}}\mu_k\le 1$. Define the two radii by

$$A=\max_{0\le k<j}\left(\frac{|a_k|}{\mu_k|a_j|}\right)^{1/(d_j-d_k)},\qquad B=\min_{j<k\le n}\left(\frac{\mu_k|a_j|}{|a_k|}\right)^{1/(d_k-d_j)}.$$

Both index sets are nonempty, and each fractional power denotes a positive real root. If

$$A<|m|-|q|<|m|+|q|<B,$$

then $f$ is irreducible in $\mathbb Q[X]$. This is the interior-index case; neither endpoint index $j=0$ nor $j=n$ is included.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Weighted coefficient bounds give a root-free annulus](weighted-root-free-annulus.md)
- [An annulus without roots gives an irreducibility test](annulus.md)
- Monotonicity of positive integer powers on the positive real axis.

## Proof

For $k<j$, raising the bound defining $A$ to the positive power $d_j-d_k$ gives $|a_k|A^{d_k-d_j}\le \mu_k|a_j|$. For $k>j$, raising the bound defining $B$ to the positive power $d_k-d_j$ gives $|a_k|B^{d_k-d_j}\le \mu_k|a_j|$. The weighted root estimate excludes complex roots with $A<|z|<B$. The strict inequalities placing $|m|-|q|$ and $|m|+|q|$ in this interval then give irreducibility by the annulus test.

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Theorem 1.2 and Lemma 1.1, p. 512; proof of Theorem 1.2, pp. 515–516.
