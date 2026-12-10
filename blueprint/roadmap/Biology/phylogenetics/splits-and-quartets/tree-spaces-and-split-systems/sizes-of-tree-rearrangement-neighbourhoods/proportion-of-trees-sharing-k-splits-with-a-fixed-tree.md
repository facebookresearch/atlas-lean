# Proportion of trees sharing k splits with a fixed tree

**Setting.** Let $UB(n)$ be the set of unrooted binary phylogenetic trees on $n$ labelled leaves, so $|UB(n)|=(2n-5)!!$. A split of a tree is the bipartition of the leaves obtained by deleting one edge; it is non-trivial if both parts have at least two leaves, and a binary tree with $n$ leaves has $i_0=n-3$ non-trivial splits.

**Theorem.** Let $T_0$ be any phylogenetic tree on $n$ leaves with $i_0$ internal edges, and let $\pi_k(T_0)$ be the proportion of trees in $UB(n)$ that share at least $k$ non-trivial splits with $T_0$. Then

$$\pi_k(T_0)\le\frac{1}{2^k\,k!}\qquad\text{for }k=1,2,\dots,i_0,$$

and $\pi_k(T_0)=0$ for $k>i_0$.

In particular, a uniformly random binary tree shares even one non-trivial split with a fixed tree with probability at most $1/2$, and the probability of sharing many splits decays faster than exponentially in $k$, uniformly in $n$.

## Sources

- Jamie V. de Jong, Jeanette C. McLeod, Mike Steel, "Neighbourhoods of phylogenetic trees: exact and asymptotic counts", arXiv:1508.03774 (2015): Section 3, subsection "Shared Splits" (the theorem bounding $\pi_k(T_0)$). <https://doi.org/10.48550/arXiv.1508.03774> Published version: SIAM Journal on Discrete Mathematics 30 (2016) 2265–2287, <https://doi.org/10.1137/15m1035070>.
