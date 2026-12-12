# Survival of a proper-clause prefix

Fix $n,k\in\mathbb N$. Let $S$ be a finite set of Boolean assignments on $n$ variables, let $\omega=(\omega_j)_{j\ge0}$ be a stream of proper $k$-clauses, and let $g\in\mathbb N$. The set $S$ **survives the prefix of length $g$** when there is one assignment $a\in S$ such that

$$
a\text{ satisfies }\omega_j\qquad\text{for every }j<g.
$$

The same assignment must satisfy every clause in the prefix. In particular, the prefix of length zero survives exactly when $S$ is nonempty.

## Remarks

The source's claims beyond the statement above. Proper clauses carry a uniform law and streams carry the corresponding infinite product law. The complement of prefix survival defines a block-kill probability. Iterating the finite clause-averaging operator defines survival values and their totalized lifetime, while the first failing prefix is an extended-natural infimum. Separate pages record the [common-witness characterization](prefix-survives-iff.md), [one-step survival](survival-value-succ.md), [lower bounds on first failure](le-first-failure-iff.md), and the clipping identities.

## Sources

- OpenAI, `SATSharpness.lean`, lines 13–56, and `SATVariance.lean`, lines 11–52, in `openai/math` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
