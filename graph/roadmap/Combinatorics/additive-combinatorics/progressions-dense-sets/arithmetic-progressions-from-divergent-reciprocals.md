# Arithmetic progressions from divergent reciprocals

Let $A\subseteq\mathbb N$ and let $u_n$ be $1/n$ for positive $n\in A$ and zero otherwise (in particular $u_0=0$, regardless of whether $0\in A$). If $\sum_n u_n$ is not summable, then for each natural $k$ there exist $a,d\in\mathbb N$ with $d>0$ and $a+id\in A$ for all $0\le i<k$. For $k=0$ the membership condition is vacuous.

## Depends on

- Restricted reciprocal series with zero convention and natural arithmetic progressions of positive step.

## Proof depends on

- [Progressions from divergent reciprocals under a summable dyadic extremal bound](progressions-from-divergent-reciprocals-under-a-dyadic-bound.md)

## Expansion

The reduction above leaves the finite quantitative input: for each length $k\ge2$, convergence of the series $\sum_{m\ge0}r_k(2^m)/2^m$, where $r_k(N)$ is the largest size of a subset of $\{1,\ldots,N\}$ with no length-$k$ arithmetic progression of positive common difference. Record it as a page once a source settles it. For $k=3$, an expansion can start from [Kelley–Meka: Roth numbers are below every power of the logarithm](bounds-for-roth-numbers/roth-number-log-power-decay-holds.md), whose $r_3(N)$ is the largest size of a progression-free subset of $\{0,\ldots,N-1\}$ instead. The cited formalization derives the input, as [`QuantitativeDensityBound.summable_dyadic`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean#L104-L108), from the bound it calls [`QuantitativeDensityBound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean#L31-L35), for lengths $k\ge3$. Treat lengths 0 and 1 separately; do not replace divergent reciprocals by positive upper density.

## Sources

- [Claimed statement: `OAI.Erdos3.manuscriptReciprocalProgressionTheorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ErdosReciprocal.lean#L31-L33)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/159.md)
- [Finite extremal number on the initial interval](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean#L6-L16), and [the exact summability input to the reciprocal reduction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Reciprocal.lean#L43-L90).
