# Proportion of trees sharing k splits with a fixed tree

**Setting.** Let $UB(n)$ be the set of unrooted binary phylogenetic trees on $n \ge 3$ labelled leaves, so $|UB(n)|=(2n-5)!!$. A split of a tree is the bipartition of the leaves obtained by deleting one edge; it is non-trivial if both parts have at least two leaves. A split system $S_0$ on the leaves, away from a fixed leaf $a$, is a pairwise compatible family of non-trivial sides; let $i_0 = |S_0|$ and let $\pi_k(S_0)$ be the proportion of trees in $UB(n)$ that share at least $k$ non-trivial splits with $S_0$.

**Theorem.** The proportion satisfies

$$\pi_k(S_0)\le\frac{1}{2^k\,k!}\qquad\text{for }k=1,2,\dots,i_0,$$

and $\pi_k(S_0)=0$ for $k>i_0$.

In particular, the case $k = 1$ gives the bound $1/2$, and the probability of sharing many splits decays faster than exponentially in $k$, uniformly in $n$. Such an $S_0$ arises as the non-trivial splits of an arbitrary (possibly non-binary) phylogenetic tree $T_0$ with $i_0$ internal edges; the binary case is the instance `S₀ = (clusterSet T₀ a).filter (IsNontrivialSplit n)` with $i_0 = n - 3$, so a uniformly random binary tree shares even one non-trivial split with a fixed tree with probability at most $1/2$.

## Sources

- Jamie V. de Jong, Jeanette C. McLeod, Mike Steel, "Neighbourhoods of phylogenetic trees: exact and asymptotic counts", arXiv:1508.03774 (2015): Section 3, subsection "Shared Splits" (the theorem bounding $\pi_k(T_0)$). <https://doi.org/10.48550/arXiv.1508.03774> Published version: SIAM Journal on Discrete Mathematics 30 (2016) 2265–2287, <https://doi.org/10.1137/15m1035070>.
