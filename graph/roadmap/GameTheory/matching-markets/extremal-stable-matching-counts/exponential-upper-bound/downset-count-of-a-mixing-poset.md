# Exponential bound on the downsets of a mixing poset

There is an absolute real constant $C\ge 1$ such that for every positive
integer $k$, every finite $k$-mixing poset $V$ has at most $C^k$ downsets.
A downset is a subset $D\subseteq V$ such that $x\le y$ and $y\in D$ imply
$x\in D$. The count includes the empty set and $V$ itself.

## Expansion

Separate the critical-element estimate (Lemma 3.1) from the recursive count.
Bound the two branches according to membership of the critical element,
control the number of choices across the size ranges and handle the small
remaining posets.

## Depends on

- [Mixing poset](mixing-poset.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §2, Definition 2.3 on p. 4 and Theorem 2.5 on p. 5; §3, pp. 6–7. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
