# The derivative has no zeros on the circle under the strong test

Let $P(z)=\sum_{k=0}^n a_k z^k$ be self-inversive of degree $n\ge1$ over $\mathbb C$. If $0\le\ell<n/2$ is an integer and

$$|a_{n-\ell}|>\frac{n}{2(n-2\ell)}\sum_{\substack{0\le k\le n\\k\ne\ell,\,k\ne n-\ell}}|a_k|,$$

then $P'$ has $n-\ell-1$ zeros in $|z|<1$ and $\ell$ in $|z|>1$, counted with multiplicity. It has no zero on $|z|=1$. Thus a zero of $P$ there cannot be multiple.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [L1 norm as a sum up to the degree](../l1-norm-eq-sum-range.md), for the sum of coefficient moduli before excluding a pair of indices.
- [Double root criterion](../../taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md)

## Proof depends on

- [A dominant term in the reflected derivative](dominant-coefficient.md)
- [The symmetry across the unit circle](reciprocal-pairs.md)
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [A nonvanishing derivative excludes a double root](../../taylor-expansion-and-double-roots/not-sq-dvd-of-derivative-eval-ne-zero.md)

## Expansion

The inputs for the simplicity step in Vieira, (1.17)–(1.18), p. 3, are the strict Rouché count for the derivative, its reflected outside count and the double-root test.

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, proof of the theorem, (1.17)–(1.18) and the subsequent derivative count and simplicity argument, p. 3.
