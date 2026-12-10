# The Kahn-Kalai expectation threshold q(F)

Let $X$ be finite and let $\mathcal F\subseteq 2^X$ be any family. A cover is a family
$\mathcal G\subseteq 2^X$ such that each $T\in\mathcal F$ contains some $S\in\mathcal G$.
Write $q(\mathcal F)$, also denoted $q_c(\mathcal F)$, for the supremum **in $[0,1]$** of the
parameters $0<p<1$ for which there is a cover of cost $\sum_{S\in\mathcal G}p^{|S|}\le 1/2$.
The supremum is zero if there is no such parameter.

## Related results

For nontrivial increasing families, $q$ [lower-bounds](expectation-threshold-lower-bounds-the-threshold.md)
the [half-probability threshold](../thresholds-and-expectation-thresholds/p-c.md). For every family,
$q$ is [at most](../thresholds-and-expectation-thresholds/q-c-le-q-f.md) the
[fractional expectation-threshold](../thresholds-and-expectation-thresholds/q-f.md), defined through
[weakly $p$-small families](../thresholds-and-expectation-thresholds/is-weakly-small.md).

## Expansion

Derived here, not stated by the cited sources: the definition for every family, where the sources
define it for nontrivial increasing families. The empty family has threshold one, since the empty
cover works for every parameter $0<p<1$. If $\varnothing\in\mathcal F$, every cover includes
$\varnothing$, which alone costs one, so the threshold is zero. A family and its upward closure have
exactly the same covers. For a nontrivial increasing family this supremum agrees with the maximum in
the usual definition of $p$-smallness: the singleton subsets of $X$ cover every member, so a small
positive parameter works; each cover has continuous cost and costs at least one at $p=1$; and since
there are only finitely many covers, the largest feasible parameter is attained in $(0,1)$.

## Sources

- Jeff Kahn, Gil Kalai, "Thresholds and expectation thresholds", Combinatorics, Probability and Computing 16(3) (2007).
- Michel Talagrand, "Are many small sets explicitly small?", STOC (2010).
- Jinyoung Park, Huy Tuan Pham, "A proof of the Kahn-Kalai conjecture", Journal of the AMS 37(1) (2024); arXiv:2203.17207.
- Bryan Park and Jan Vondrák, [*A simple proof of the non-uniform Kahn–Kalai conjecture*](https://arxiv.org/abs/2306.12576v1), arXiv:2306.12576v1, §1, Definitions 2 and 3 and the uniform setting, p. 1, for nontrivial increasing families.
