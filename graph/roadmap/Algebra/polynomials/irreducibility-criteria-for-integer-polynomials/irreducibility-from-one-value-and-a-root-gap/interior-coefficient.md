# An interior coefficient dominating the other terms

Let $n\ge 2$ be an integer and let $f(X)=\sum_{i=0}^n a_iX^{d_i}$, where $a_0,\ldots,a_n$ are nonzero integers and $0=d_0<d_1<\cdots<d_n$ are integer exponents. Suppose that $f(m)=pq$ for an integer $m$, a positive prime $p$, and a nonzero integer $q$ with $|m|>|q|$.

If there is an index $j\in\{1,\ldots,n-1\}$ such that

$$|a_j|>(|m|+|q|)^{d_n-d_j}\sum_{\substack{0\le i\le n\\i\ne j}}|a_i|,$$

then $f$ is irreducible in $\mathbb Q[X]$. The exponent $d_n-d_j$ is the gap between the actual powers of $X$, not the gap between their positions in the list.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [The weighted irreducibility criterion for an interior coefficient](weighted-interior-irreducibility.md)
- Monotonicity of integer powers of a base at least one, and monotonicity of positive real roots.

## Proof

Write $r=|m|-|q|$, $R=|m|+|q|$, and $S=\sum_{i\ne j}|a_i|$, with the sum over $0\le i\le n$. Since $m$ and $q$ are integers and $q\ne 0$, we have $1\le r<R$. Set $\mu_k=|a_k|/S$ for $k\ne j$ and $\mu_j=1$. The weights other than $\mu_j$ sum to one, and the coefficient hypothesis gives $\mu_k|a_j|>|a_k|R^{d_n-d_j}$ for every $k\ne j$.

For $k<j$, we have $r^{d_k-d_j}\le 1\le R^{d_n-d_j}$. Hence $|a_k|r^{d_k-d_j}<\mu_k|a_j|$, so the corresponding term in the maximum defining the inner radius is strictly less than $r$. For $k>j$, we have $R^{d_k-d_j}\le R^{d_n-d_j}$. Hence $|a_k|R^{d_k-d_j}<\mu_k|a_j|$, so the corresponding term in the minimum defining the outer radius is strictly greater than $R$. Both families are finite and nonempty. The weighted criterion now applies.

## Example

Take $f(X)=1-X+X^2+X^3+191X^4-X^5-X^6-X^7$. At $m=2$ the value is the prime $2843$, so take $q=1$. For the term of degree four, the sum of the other absolute coefficients is $7$ and the threshold is $3^{7-4}\cdot 7=189<191$. Thus $f$ is irreducible over $\mathbb Q$.

## Related results

- [A dominant constant coefficient and a single integer value](dominant-constant.md)
- [A dominant leading coefficient and a single integer value](dominant-leading.md)
- [Dumas irreducibility criterion](../irreducible-of-dumas-padic-criterion.md)

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Corollary 1.3 and the preceding choice of weights, p. 513; Section 3, example (i), p. 519.
