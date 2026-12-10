# Proportion of trees sharing k splits with a fixed tree

**Setting.** Let $n\ge3$, and let $UB(n)$ be the set of unrooted binary phylogenetic trees on $n$ labelled leaves. A split of a tree is the bipartition of the leaves obtained by deleting one edge; it is non-trivial if both parts have at least two leaves.

**Theorem.** Let $S_0$ be a set of pairwise compatible non-trivial splits of the $n$ leaves, let $i_0=|S_0|$, and let $\pi_k(S_0)$ be the proportion of trees in $UB(n)$ that have at least $k$ of the splits in $S_0$. Then

$$\pi_k(S_0)\le\frac{1}{2^k\,k!}\qquad\text{for }k=1,2,\dots,i_0,$$

and $\pi_k(S_0)=0$ for $k>i_0$.

In particular, the case $k = 1$ gives the bound $1/2$, and the probability of sharing many splits decays faster than exponentially in $k$, uniformly in $n$.

## Sources

- Jamie V. de Jong, Jeanette C. McLeod, Mike Steel, "Neighbourhoods of phylogenetic trees: exact and asymptotic counts", arXiv:1508.03774 (2015): Section 3, subsection "Shared Splits" (the theorem bounding $\pi_k(T_0)$). <https://doi.org/10.48550/arXiv.1508.03774> Published version: SIAM Journal on Discrete Mathematics 30 (2016) 2265–2287, <https://doi.org/10.1137/15m1035070>.
