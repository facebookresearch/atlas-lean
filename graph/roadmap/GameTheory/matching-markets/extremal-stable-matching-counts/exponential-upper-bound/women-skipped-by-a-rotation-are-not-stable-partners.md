# Women skipped by a rotation are not stable partners

When a rotation moves a man down his list, no woman he passes over is his partner in any stable matching.

**Lemma (Gusfield and Irving).** Fix a preference profile for $n$ men and $n$ women. Let $(m_i, w_i)$ and $(m_{i+1},
w_{i+1})$ be consecutive pairs, with indices taken modulo $k$, of a list $((m_0, w_0), \ldots, (m_{k-1}, w_{k-1}))$
[exposed](rotations-and-the-rotation-poset.md) in some stable matching, and let $w$ be a woman such that $m_i$ prefers
$w_i$ to $w$ and $w$ to $w_{i+1}$. Then no stable matching matches $m_i$ with $w$.

## Depends on

- [Rotations and the rotation poset of a preference profile](rotations-and-the-rotation-poset.md)
- [Stable matching](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion links pages for the steps of the proof of Lemma 2.5.1 in Gusfield and Irving's book, which the read
source cites for this statement; that proof was not read.

## Sources

- D. Gusfield and R. W. Irving, *The Stable Marriage Problem: Structure and Algorithms*, MIT Press, 1989, Lemma 2.5.1 (not read; unverified).
- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §4, Lemma 4.3 on p. 8, citing Gusfield and Irving. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
