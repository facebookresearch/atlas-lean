# Rotations and the rotation poset of a preference profile

A rotation is a cyclic list of couples of a stable matching that can be shifted along by one place, each man moving to
the next woman down his list who would accept him; rotations are ordered by which must be shifted before which.

Fix a [preference profile](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/preference-profile.md) for $n$ men and $n$ women, with the strict preferences of the
men and of the women that their rankings induce ([men](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/man-prefs.md), [women](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/woman-prefs.md)). For a
[stable matching](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md) $M$ write $M(m)$ for the partner of a man $m$ and $M(w)$ for that of a
woman $w$.

*Exposed lists and rotations.* Let $k \ge 2$. A list $\rho = ((m_0, w_0), \ldots, (m_{k-1}, w_{k-1}))$ of $k$ distinct
pairs is *exposed* in a stable matching $M$ if $M(m_i) = w_i$ for every $i$ and, for every $i$, with indices taken
modulo $k$, the woman $w_{i+1}$ is the one that $m_i$ ranks highest among the women $w$ such that $m_i$ prefers $w_i$
to $w$ and $w$ prefers $m_i$ to $M(w)$. A *rotation* of the profile is the set of pairs of a list exposed in some
stable matching; lists that differ by a cyclic shift give the same rotation. A man or woman *belongs to* a rotation
if he or she occurs in one of its pairs. Write $R$ for the set of rotations.

*Elimination.* If the list $\rho$ above is exposed in $M$, *eliminating* $\rho$ from $M$ gives the matching $M'$ in
which $m_i$ is matched with $w_{i+1}$ for every $i$, with all other pairs of $M$ kept.

*Rotation poset.* Let $M_0$ be the [man-optimal stable matching](../../lattice-of-stable-matchings/man-optimal.md). An *elimination sequence* is a finite sequence
$M_0, M_1, \ldots, M_r$ of stable matchings in which each $M_j$ is obtained from $M_{j-1}$ by eliminating a list
exposed in $M_{j-1}$; the rotation formed by the pairs of that list is *eliminated at step $j$*. For distinct
$\rho, \rho' \in R$ put $\rho \prec \rho'$ if, in every elimination sequence in which $\rho'$ is eliminated at some
step, $\rho$ is eliminated at an earlier step, and let $\rho \preceq \rho'$ mean $\rho = \rho'$
or $\rho \prec \rho'$. The pair $(R, \preceq)$ is the *rotation poset* of the profile.

## Depends on

- [Preference profile for $n$ men and $n$ women](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/preference-profile.md)
- [Men's preferences induced by rankings](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/man-prefs.md)
- [Women's preference orders of a profile](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/woman-prefs.md)
- [Stable matching](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md)
- [A man-optimal stable matching](../../lattice-of-stable-matchings/man-optimal.md)

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §4, Definitions 4.1 and 4.4 on p. 8 and the elimination process and rotation poset on pp. 8–9. The source defines $\rho \prec \rho'$ as $\rho$ having to be eliminated before $\rho'$ (p. 9) and leaves the details to Irving and Leather and to Gusfield and Irving (footnote 8); reading "having to" over all elimination sequences from the man-optimal matching is this page's. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
