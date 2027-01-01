# Rotations that share an agent are comparable

Two rotations to which the same man or the same woman belongs are ordered in the rotation poset.

**Lemma (Karlin, Oveis Gharan and Weber).** For every preference profile for $n$ men and $n$ women, if a man or a
woman belongs to two distinct [rotations](rotations-and-the-rotation-poset.md) $\rho$ and $\rho'$, then $\rho \prec \rho'$ or $\rho' \prec \rho$.

## Depends on

- [Rotations and the rotation poset of a preference profile](rotations-and-the-rotation-poset.md)

## Proof depends on

- [Stable matchings correspond to downsets of the rotation poset](stable-matchings-correspond-to-downsets-of-the-rotation-poset.md), for the stable matching reached by eliminating the rotations below a given one
- [A couple belongs to at most one rotation](a-pair-lies-in-at-most-one-rotation.md), so that the rotation moving the man past a woman does not contain her
- [Women skipped by a rotation are not stable partners](women-skipped-by-a-rotation-are-not-stable-partners.md), for the contradiction

## Expansion

A good expansion links a page for the symmetry between men and women that the source uses to reduce the case of a shared
woman to that of a shared man: an order-reversing bijection between the rotations of a profile and those of the profile
with the two sides exchanged, under which a rotation and its image involve the same men and women.

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §4, Claim 4.6 with its proof and footnote 9, p. 9. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
