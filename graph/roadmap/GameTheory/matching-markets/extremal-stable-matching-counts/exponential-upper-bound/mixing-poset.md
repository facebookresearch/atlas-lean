# Mixing poset

Let $k$ be a positive integer. A finite partially ordered set $V$ is
*$k$-mixing* if there is an indexed family $C_1,\ldots,C_k$ of subsets
of $V$ with the following properties:

- Each $C_i$ is a chain: any two of its elements are comparable.
- The chains cover $V$. They need not be disjoint.
- For every $U\subseteq V$,

    $$
    |\{i\in\{1,\ldots,k\}:C_i\cap U\ne\varnothing\}|\ge 2\sqrt{|U|}.
    $$

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §2, Definitions 2.1–2.2 on p. 4 and Definition 2.4 on p. 5; see also the chains indexed by agents on p. 9. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
