# Stable matching counts as downset counts

Fix $n\ge 1$ agents on each side of a two-sided market. Each agent ranks
all agents on the opposite side in strict order. There exists a finite
$2n$-mixing poset whose number of downsets equals the number of stable
bijections for this profile. Here a downset contains every element below
any of its members.

Theorem 2.6 of Karlin, Oveis Gharan and Weber (p. 6) uses $n$ for the
**total** number of agents. Here $n$ counts agents on one side, so the
mixing parameter is $2n$, one chain per agent (§4, p. 9).

## Depends on

- [Preference profile for $n$ men and $n$ women](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/preference-profile.md)
- [Stable matching](../../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md)
- [Stable Matching Count](../../../../Combinatorics/elementary-enumeration/counting-stable-matchings/stable-matching-count.md)
- [Mixing poset](mixing-poset.md)

## Proof depends on

- [Rotations and the rotation poset of a preference profile](rotations-and-the-rotation-poset.md), for the rotation poset and the agents of each rotation
- [Stable matchings correspond to downsets of the rotation poset](stable-matchings-correspond-to-downsets-of-the-rotation-poset.md), with the rotation poset as the poset
- [Rotations that share an agent are comparable](rotations-sharing-an-agent-are-comparable.md), so that the rotations to which one agent belongs form a chain
- [A set of rotations involves many agents](rotation-sets-involve-many-agents.md), for the mixing inequality

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, §1, p. 2 and Theorem 2.6 on p. 6, with the total number of agents as parameter; §4, pp. 8–9, especially Theorem 4.5 and Claims 4.6–4.7. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
