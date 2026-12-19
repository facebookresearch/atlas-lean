# An interior coefficient dominating the other terms

Let $f(X)=\sum_{i=0}^n a_iX^{d_i}$ with $n\ge2$, nonzero integer coefficients $a_i$, and integer exponents $0=d_0<d_1<\cdots<d_n$. Suppose $f(m)=pq$ for an integer $m$, a positive prime $p$, and a nonzero integer $q$ with $|m|>|q|$.

If some $j\in\{1,\ldots,n-1\}$ satisfies

$$|a_j|>(|m|+|q|)^{d_n-d_j}\sum_{\substack{0\le i\le n\\ i\ne j}}|a_i|,$$

then $f$ is irreducible in $\mathbb Q[X]$. The exponent is the difference of the actual powers of $X$, not the difference of their positions in the list.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [An annulus without roots gives an irreducibility test](irreducibility-from-a-root-free-annulus.md)
- The weighted root estimate in Bonciocat–Bonciocat, Theorem 1.2 (p. 512, proof pp. 515–516), is the additional input. The paragraph before Corollary 1.3 on p. 513 chooses weights proportional to the absolute coefficients other than the selected one.

## Expansion

Specialize the weighted estimate as in Bonciocat–Bonciocat, Corollary 1.3 (p. 513).

## Related results

- [A dominant constant coefficient and a single integer value](dominant-constant.md)
- [A dominant leading coefficient and a single integer value](dominant-leading.md)
- [Dumas irreducibility criterion](../irreducible-of-dumas-padic-criterion.md)

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Theorem 1.2, p. 512; Corollary 1.3 and the weight choice preceding it, p. 513; proof of Theorem 1.2, pp. 515–516.
