# A weaker coefficient test giving a lower bound on unit-circle roots

Let $P(z)=\sum_{k=0}^n a_kz^k$ be self-inversive over $\mathbb C$ of degree $n\ge1$. For an integer $0\le\ell<n/2$, suppose

$$|a_{n-\ell}|>\frac12\sum_{\substack{0\le k\le n\\k\ne\ell,\,k\ne n-\ell}}|a_k|.$$

Then at least $n-2\ell$ roots of $P$ lie on the unit circle. This is a lower bound, not in general an exact count. The conclusion here does not assert simplicity.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [L1 norm as a sum up to the degree](../l1-norm-eq-sum-range.md), for the sum of coefficient moduli before excluding a pair of indices.

## Proof depends on

- [The paired terms on the circle form a real cosine](paired-phase.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Expansion

Formalize the alternating signs at successive extrema of the selected cosine and the intermediate-value step in Vieira, (1.19)–(1.21), pp. 3–4.

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, (1.19), p. 3, and the sign-change argument following (1.21), p. 4.
