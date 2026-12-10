# The integral expectation-threshold is at most the fractional one

For every family $\mathcal F$ of subsets of a finite set, $q_c(\mathcal F)\le q_f(\mathcal F)$,
where $q_c$ is the [integral expectation-threshold](../expectation-threshold-theorem-and-applications/kahn-kalai-expectation-threshold.md)
and $q_f$ the [fractional expectation-threshold](q-f.md).

## Expansion

Derived here, not stated by the cited sources: the inequality for every family, not only for
nontrivial increasing ones. If a cover $G$ witnesses that $q$ is admissible for $q_c$, its indicator
$g(S)=\mathbf 1_{S\in G}$ gives each $T\in\mathcal F$ weight at least one and has the same cost
$\sum_{S\in G}q^{|S|}\le 1/2$. Thus $q$ is also admissible for $q_f$; take suprema.

## Sources

- Keith Frankston, Jeff Kahn, Bhargav Narayanan and Jinyoung Park, [*Thresholds versus fractional expectation-thresholds*](https://arxiv.org/abs/1910.13433v2), arXiv:1910.13433v2, §1, the first inequality in (3), p. 2, for nontrivial increasing families; published in Ann. of Math. 194(2) (2021).
