# The disease-free periodic solution with regional pulse vaccination

Let $N\ge1$, $B_i\ge0$ and $\mu_i>0$ for $1\le i\le N$, and let $(m_{ij})$ be a real matrix with $m_{ij}\ge0$ for $i\ne j$ and $\sum_im_{ij}=0$ for every $j$. Consider

$$
\dot S_i=B_i-\mu_iS_i+\sum_jm_{ij}S_j\qquad(1\le i\le N)
$$

with pulses $S_i(t_{i,n}^+)=(1-\psi_{i,n})S_i(t_{i,n}^-)$, $0\le\psi_{i,n}\le1$, whose times and fractions form for each $i$ a $\tau$-periodic schedule with finitely many pulses in a period. Two regions can have pulses at the same time or at different times. At a pulse time the value of a solution is its left limit, the value before the pulse.

1. There is exactly one $\tau$-periodic solution $\overline S(t)$. Its components are nonnegative.
2. For any two solutions $S,S'$ and $t\ge s$, with $\mu_0=\min_i\mu_i$,

    $$
    \sum_i|S_i(t)-S_i'(t)|\le e^{-\mu_0(t-s)}\sum_i|S_i(s)-S_i'(s)| .
    $$

    So every solution approaches $\overline S$ exponentially.

This is the disease-free part of the [model with pulse vaccination](pulse-vaccination-model-for-connected-regions.md), with $B_i=(1-p_i)b_i$.

## Depends on

None.

## Proof depends on

- [Metzler matrices generate nonnegative semigroups](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-nonneg-of-off-diag-nonne.md)
- [Banach's fixed-point theorem: existence](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md) and [uniqueness](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Expansion

Compare the statement with Proposition 2 of the cited article.

## Sources

- Cameron Browne, Robert Smith?, Lydia Bourouiba, "From regional pulse vaccination to global disease eradication: insights from a mathematical model of Poliomyelitis", Journal of Mathematical Biology 71(1) (2015), 215–253, <https://doi.org/10.1007/s00285-014-0810-y>; arXiv version (2013), <https://doi.org/10.48550/arXiv.1309.0265>, to which the locators refer: Section 3, Proposition 2, for the disease-free solution.

The proof is derived here.
