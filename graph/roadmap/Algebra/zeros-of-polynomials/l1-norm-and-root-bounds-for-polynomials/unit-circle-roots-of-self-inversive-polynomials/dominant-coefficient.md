# A dominant term in the reflected derivative

For a self-inversive complex polynomial $P(z)=\sum_{k=0}^n a_kz^k$ of degree $n\ge1$, fix an integer $0\le\ell<n/2$. Set

$$S_\ell=\sum_{\substack{0\le k\le n\\ k\ne\ell,\,k\ne n-\ell}} |a_k|.$$

Suppose $|a_{n-\ell}|>\dfrac{n}{2(n-2\ell)}S_\ell$. In the reflected derivative $Q(z)=\sum_{k=1}^n k\overline{a_k}z^{n-k}$, let $F(z)=(n-\ell)\overline{a_{n-\ell}}z^\ell$. On the entire unit circle $|F(z)|>|Q(z)-F(z)|$. Consequently $Q$ has exactly $\ell$ zeros, counted with multiplicity, in $|z|<1$.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [Cohn’s disk count for the reflected derivative](cohn.md)
- [L1 norm as a sum up to the degree](../l1-norm-eq-sum-range.md), for the sum of coefficient moduli before excluding a pair of indices.

## Proof depends on

- [The symmetry across the unit circle](reciprocal-pairs.md)
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md)

## Expansion

Use the paired coefficient moduli in Vieira, (1.12)–(1.16), pp. 2–3, to verify the strict boundary estimate required by Rouché.

## Related results

- [The strict coefficient test on a disk](https://github.com/facebookresearch/atlas-lean/blob/1bf6ca6411a927c0658ea026c8f98b8d620b24b5/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/coefficient-test.md)

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, (1.8)–(1.16) and the disk count immediately after (1.16), pp. 2–3.
