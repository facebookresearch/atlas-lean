# Thresholds versus fractional expectation-thresholds

There is a real constant $C$ such that for every finite set $X$ and every increasing family
$\mathcal F\subseteq 2^X$ whose largest minimal member has size $\ell(\mathcal F)\ge 2$,

$$
p_c(\mathcal F)\le C\,q_f(\mathcal F)\ln\ell(\mathcal F).
$$

Here $p_c$ is the threshold, $q_f$ is the fractional expectation-threshold, and $\ln$ is the
natural logarithm. The same $C$ serves every $X$ and every $\mathcal F$.

## Expansion

Derived here, not stated by the cited sources: the source's Theorem 1.1 states the bound, with
$\log\ell(\mathcal F)$, for every increasing family. The hypothesis $\ell(\mathcal F)\ge 2$ is
needed: at $\ell(\mathcal F)=1$ the logarithm vanishes, whereas a nontrivial increasing family has
positive threshold. For $\ell(\mathcal F)\ge 2$ the base of the logarithm changes only the constant.
A related statement with the [numerical coefficient](k.md) $12/\ln 2$ is the
[reduction from the uniform integral bound](threshold-le-of-integral-bound.md), which assumes an
integral estimate.

## Sources

- Keith Frankston, Jeff Kahn, Bhargav Narayanan and Jinyoung Park, [*Thresholds versus fractional expectation-thresholds*](https://arxiv.org/abs/1910.13433v2), arXiv:1910.13433v2, §1, Theorem 1.1, p. 1; published in Ann. of Math. 194(2) (2021).
