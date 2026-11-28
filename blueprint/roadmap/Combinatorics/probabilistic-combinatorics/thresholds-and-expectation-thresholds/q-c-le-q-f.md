# The integral expectation-threshold is at most the fractional one

For every family $\mathcal F$ of subsets of a finite set, $q_c(\mathcal F)\le q_f(\mathcal F)$.
Indeed, if an [integral cover](../expectation-threshold-theorem-and-applications/kahn-kalai-expectation-threshold.md) $G$ witnesses that $q$ is admissible for $q_c$, its indicator
$g(S)=\mathbf 1_{S\in G}$ gives each $T\in\mathcal F$ weight at least one and has the same cost
$\sum_{S\in G}q^{|S|}\le 1/2$. Thus $q$ is also admissible for $q_f$; take suprema.

## Sources

- Keith Frankston, Jeff Kahn, Bhargav Narayanan and Jinyoung Park, [*Thresholds versus fractional expectation-thresholds*](https://doi.org/10.4007/annals.2021.194.2.2), §1, first inequality in (3) of the [arXiv version](https://arxiv.org/abs/1910.13433).
