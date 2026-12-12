# A strict coefficient test giving the exact number of unit-circle roots

Let $P(z)=\sum_{k=0}^n a_kz^k$ be a degree-$n$ self-inversive complex polynomial, with $n\ge1$. Choose an integer $0\le\ell<n/2$. If

$$|a_{n-\ell}|>\frac{n}{2(n-2\ell)}\sum_{\substack{0\le k\le n\\k\ne\ell,\,k\ne n-\ell}}|a_k|,$$

then exactly $n-2\ell$ roots of $P$ lie on $|z|=1$, and all of these roots are simple. There are $\ell$ roots in the open disk and $\ell$ outside the closed disk, counted with multiplicity. The simplicity conclusion concerns the roots **on** the circle.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [L1 norm as a sum up to the degree](../l1-norm-eq-sum-range.md), for the sum of coefficient moduli before excluding a pair of indices.
- [Double root criterion](../../taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md)

## Proof depends on

- [Cohn’s disk count for the reflected derivative](cohn.md)
- [A dominant term in the reflected derivative](dominant-coefficient.md)
- [The symmetry across the unit circle](reciprocal-pairs.md)
- [The derivative has no zeros on the circle under the strong test](derivative-on-the-circle.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Expansion

Combine the two open-region counts and the derivative exclusion on the boundary in Vieira’s proof of (1.5), p. 3.

## Related results

- [A successful Pellet test counts roots with multiplicity](https://github.com/facebookresearch/atlas-lean/blob/1bf6ca6411a927c0658ea026c8f98b8d620b24b5/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/pellet-count.md)

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, theorem, (1.5), pp. 1–2, and the root counts and simplicity argument on p. 3 after (1.16)–(1.18).
