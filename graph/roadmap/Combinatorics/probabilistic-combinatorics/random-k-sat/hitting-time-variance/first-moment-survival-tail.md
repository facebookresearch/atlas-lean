# First-moment tail for the first unsatisfiable prefix

The following is claimed in the openai/math formal development (revision 3344da59) and its manuscript "Variance of the Random k-SAT Hitting Time" (a preprint; no published version is listed).

For integers $n\ge k\ge1$, draw independent uniform proper $k$-clauses on $n$ Boolean variables, with replacement. Let $F_n$ be the first unsatisfiable prefix length, equal to $\infty$ if every prefix is satisfiable, and put $q_k=1-2^{-k}$. For each integer $m\ge0$,

$$
\Pr(F_n>m)\le 2^n q_k^m.
$$

In particular $F_n$ is finite almost surely. Its real-valued version $H_n$ (zero at infinity) has finite second moment, as does its clipping at any finite natural cap, performed before converting to a real number.

## Depends on

- [Proper-clause streams, survival and first failure](../proper-clause-stream-and-survival.md)

## Proof depends on

- [Common assignment for prefix survival](../prefix-survives-iff.md)
- [Product representation of the stream law](../stream-law-eq-infinite-pi.md)

## Sources

- OpenAI, [`assignment_survival` and `first_moment_tail`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/FirstFailure.lean#L44-L68), [almost-sure finiteness and bounded clipping](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/FirstFailure.lean#L123-L155), and [`H_memLp_two`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/Moments.lean#L55-L80).
- OpenAI, [*Variance of the Random k-SAT Hitting Time*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026/article.pdf), equation (5.1). The source is a preprint; no published version is listed.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
