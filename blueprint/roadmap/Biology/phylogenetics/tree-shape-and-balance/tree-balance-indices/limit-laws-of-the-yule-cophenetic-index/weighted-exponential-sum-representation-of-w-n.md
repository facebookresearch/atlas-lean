# Weighted exponential sum representation of W_n

This page concerns how the scaled continuous cophenetic index of a Yule tree is built from the tree's topology and its branch lengths. It asks how to write the index as a sum over the inter-speciation times.

Let $\mathcal{T}_n$ be a Yule (pure-birth) tree with speciation rate $\lambda=1$, conditioned on $n$ contemporary tips and including the root edge from the origin. For tips $i\ne j$ let $\phi^{(n)}_{ij}$ be the time from the origin to the most recent common ancestor of $i$ and $j$, and define the **continuous cophenetic index** and its scaled version

$$\Phi^{(n)} = \sum_{1\le i<j\le n}\phi^{(n)}_{ij}, \qquad W_n = \binom{n}{2}^{-1}\Phi^{(n)}.$$

Speciation events are counted from the origin, so the root is the first one. For $i=1,\dots,n-1$ let $T_i$ be the time during which the tree has exactly $i$ lineages. Thus $T_1$ is the root edge, $T_i\sim\mathrm{Exp}(i)$, and $Z_i=i\,T_i$ is the $i$-th scaled inter-speciation time. For $k=1,\dots,n-1$ let $1_k^{(n)}$ be the indicator that a uniformly sampled pair of distinct tips coalesces at the $k$-th speciation event. Write $\mathbb E[\,\cdot\mid\mathcal T_n]$ for the conditional expectation given the tree, and define the weights

$$V_i^{(n)}=\frac1i\sum_{k=i}^{n-1}\mathbb E\big[1_k^{(n)}\mid\mathcal T_n\big], \qquad i=1,\dots,n-1.$$

The ranked tree topology is the tree shape together with the order of its speciation events.

**Theorem.** $W_n = \sum_{i=1}^{n-1} V_i^{(n)} Z_i$, where $Z_1,\dots,Z_{n-1}$ are i.i.d. $\mathrm{Exp}(1)$ (the scaled inter-speciation times) and the weights are $V_i^{(n)}=\frac1i\sum_{k=i}^{n-1}\mathbb E\big[1_k^{(n)}\mid\mathcal T_n\big]$, with $1_k^{(n)}$ the indicator that a uniformly sampled pair of distinct tips coalesces at the $k$-th speciation event counted from the origin; they are functions of the ranked tree topology (the tree shape together with the order of its speciation events), not of the unranked shape alone.

## Expansion

1. Under the Yule process, while the tree has $k$ lineages all $k$ lineages extend by an $\mathrm{Exp}(k)$ time $T_k$, which adds that time to $\phi_{ij}$ for every pair not yet split. This gives the representation above.

## Sources

- K. Bartoszek, *Exact and approximate limit behaviour of the Yule tree's cophenetic index*, arXiv:1703.08954 (Theorem 2.11). <https://doi.org/10.48550/arXiv.1703.08954> Published version: Mathematical Biosciences 303:26-45, 2018, <https://doi.org/10.1016/j.mbs.2018.05.005>.
