# Inclusion and exclusion for the log-rank statistic of a union

For a binary mutation
matrix $M$ over $m$ patients sorted by survival time, censoring indicators $c$ and gene sets $S$
and $T$,

$$V(x^{S \cup T}, c) = V(x^S, c) + V(x^T, c) - \sum_{i=1}^m x^S_i x^T_i \, a_i(c),$$

with the log-rank weights $a_i(c)$ (`logRankWeight`). The correction runs over the patients
mutated both in a gene of $S$ and in a gene of $T$: a patient mutated in two genes counts once,
so the statistic, and the score, are not additive over gene sets.
