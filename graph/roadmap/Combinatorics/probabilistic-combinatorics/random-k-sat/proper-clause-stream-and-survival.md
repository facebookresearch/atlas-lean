# Survival of a proper-clause prefix

Fix $n,k\in\mathbb N$. A proper $k$-clause on $[n]$ assigns optional Boolean signs to the $n$ variables, with exactly $k$ specified signs. A Boolean assignment satisfies a clause when it agrees with at least one specified sign.

Let $S$ be a finite set of Boolean assignments, let $\omega=(\omega_j)_{j\ge0}$ be a stream of proper $k$-clauses, and let $g\in\mathbb N$. The set $S$ **survives the prefix of length $g$** when there is one assignment $a\in S$ such that

$$
a\text{ satisfies }\omega_j\qquad\text{for every }j<g.
$$

The same assignment must satisfy every clause in the prefix. In particular, the prefix of length zero survives exactly when $S$ is nonempty.

## Remarks

The source's claims beyond the statement above. The [uniform clause mass](clause-law-apply.md) and [product representation of the stream law](stream-law-eq-infinite-pi.md) have separate pages. So do the [block-kill mass formula](block-kill-probability-eq-mass.md), the [survival value at zero](survival-value-zero.md), [one more survival step](survival-value-succ.md), and the [survival sum for lifetime](lifetime-eq-tsum.md). First failure is characterized by its [lower bounds](le-first-failure-iff.md); its natural and clipped projections are covered by the pages for [infinite failure](unbounded-first-failure-of-top.md), [finite failure](unbounded-first-failure-of-nat.md), [failure after the cutoff](clipped-first-failure-of-cap-le.md), and [failure before the cutoff](clipped-first-failure-of-failure-le.md).

## Sources

- OpenAI, [SATSharpness.lean, lines 13–56](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATSharpness.lean#L13-L56) and [SATVariance.lean, lines 11–52](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATVariance.lean#L11-L52), in `openai/math` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
