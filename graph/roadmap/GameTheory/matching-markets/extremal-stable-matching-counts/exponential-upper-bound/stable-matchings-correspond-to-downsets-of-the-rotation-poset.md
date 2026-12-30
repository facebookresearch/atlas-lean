# Stable matchings correspond to downsets of the rotation poset

The stable matchings of a preference profile are in bijection with the downsets of its rotation poset.

**Theorem (Irving and Leather).** For every preference profile for $n$ men and $n$ women, the relation $\preceq$ of
the [rotation poset](rotations-and-the-rotation-poset.md) $(R, \preceq)$ is a [partial order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) on $R$, and some
bijection pairs the downsets of $(R, \preceq)$ with the [stable matchings](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md) of the profile so that
the downset $D$ paired with a stable matching $M$ is a set of rotations whose elimination, one at a time and starting
from the [man-optimal stable matching](../../lattice-of-stable-matchings/man-optimal.md), yields $M$. Here a downset is a subset $D \subseteq R$ such that
$\rho \preceq \rho'$ and $\rho' \in D$ imply $\rho \in D$. In particular, the number of stable matchings equals the
number of downsets of $(R, \preceq)$.

## Depends on

- [Rotations and the rotation poset of a preference profile](rotations-and-the-rotation-poset.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Stable matching](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md)
- [A man-optimal stable matching](../../lattice-of-stable-matchings/man-optimal.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion links pages for the steps of the proof of Theorem 4.1 in Irving and Leather's paper, which the read
source cites for the correspondence, and of the fact that the relation is a partial order, which the read source states
and for which it refers to Irving and Leather's paper and to Gusfield and Irving's book (footnote 8); neither proof was
read.

## Sources

- R. W. Irving and P. Leather, "The complexity of counting stable marriages", *SIAM Journal on Computing* 15(3) (1986), 655–667, Theorem 4.1, for the correspondence, and the rotation poset (not read; unverified).
- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §4, the elimination process on p. 8, the partial order on the rotations on p. 9 with footnote 8, which refers to Irving and Leather and to Gusfield and Irving for it, and Theorem 4.5 on p. 9, citing Irving and Leather for the correspondence. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
