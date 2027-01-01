# Large mixing posets have an element with many elements above and below it

In a large mixing poset some element has many elements both below and above it, a number growing like the power $3/2$
of the ratio of the size of the poset to its number of chains.

**Lemma (Karlin, Oveis Gharan and Weber).** There are absolute real constants $d_0 > 1$ and $c_0 > 0$ with the
following property. Let $k$ be a positive integer, let $V$ be a finite [$k$-mixing poset](mixing-poset.md) and put
$d = |V|/k$. If $d \ge d_0$, then some $v \in V$ has at least $c_0 d^{3/2}$ elements of $V$ strictly below it and at
least $c_0 d^{3/2}$ elements of $V$ strictly above it.

## Remarks

The source's claims beyond the statement above. A rough count gives $c_0 \ge 1/8$ when $d_0 > 25$ (Remark 3.4,
p. 7).

## Depends on

- [Mixing poset](mixing-poset.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for $d^{3/2}$

## Proof depends on

- [When the size of a union equals the sum of the sizes](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/when-union-size-is-additive.md), so that two subsets each holding more than half of $V$ meet

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §3, Lemma 3.1 on p. 6, and its proof in §3.1 with Claim 3.2, Corollary 3.3 and Remark 3.4, pp. 6–7. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
