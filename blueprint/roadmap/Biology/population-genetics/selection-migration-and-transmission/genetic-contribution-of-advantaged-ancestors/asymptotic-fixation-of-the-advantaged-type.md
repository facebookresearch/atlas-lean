# Asymptotic fixation of the advantaged type

This page concerns a biparental Moran population of size $N$ in which a Mendelian allele lowers the death weight of its carriers, starting with a fixed fraction $a$ of carriers. It asks whether, as $N$ grows, the advantaged type takes over the whole population or is lost.

**Model.** $N$ haploid hermaphroditic individuals. At each step two parents (mother and father) are drawn uniformly with replacement and produce one offspring, which replaces an individual chosen with probability proportional to its death weight: $1$ for advantaged individuals and $1 + s$ ($s > 0$) for others. At every locus the offspring inherits the allele of a uniformly chosen parent; the advantage is the mother's allele at the selected locus. Let $Y_n$ be the number of advantaged individuals after $n$ steps; initially $Y_0 = \lfloor aN \rfloor$. The chain $(Y_n)$ is absorbed at $0$ and at $N$. Let $T_k$ be the first time $n$ with $Y_n = k$. The advantaged type fixes when $Y_n$ reaches $N$ before $0$, that is, on the event $\{T_N < T_0\}$.

**Proposition.** Let $a \in (0,1)$ and $Y_0 = \lfloor aN \rfloor$. The advantaged type fixes with probability tending to $1$ as $N \to \infty$, that is, $\mathbb P(T_N < T_0) \to 1$.

## Proof idea

The advantaged count $Y_n$ is a birth–death chain whose embedded jump chain is a biased random walk with up-probability $(1+s)/(2+s)$, so fixation is almost certain.

## Sources

- C. Coron and Y. Le Jan, "Genetic contribution of advantaged ancestors in the biparental Moran model–finite selection", Journal of Applied Probability (2026), 1–18, <https://doi.org/10.1017/jpr.2026.10137>. Numbering as in the preprint arXiv:2502.01178v3, <https://arxiv.org/abs/2502.01178v3>: Proposition 2.4 (i).
