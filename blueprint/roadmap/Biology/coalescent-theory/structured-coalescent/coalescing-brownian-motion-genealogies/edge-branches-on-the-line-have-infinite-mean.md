# Edge branches on the line have infinite mean

This page is about the genealogical tree of coalescing Brownian motion on the line, started from $n$ equally spaced particles. It asks whether two lengths have a finite expected value. The first is the length of the branches that support a run of $m$ leaves at either end of the sample. The second is the total length of the branches that support $m$ leaves.

**Setting.** For a range expansion in the plane, coalescing Brownian motion models the angular positions of the ancestral lineages of a sample. In the linear case, start $n$ particles at $1/n, 2/n, \dots, n/n$ in $\mathbb R$. They move as independent standard Brownian motions until two meet. At that point they merge and continue as one. The trajectories form a genealogical tree of the $n$ sampled individuals. Its leaves $1, \dots, n$ are the particles in their starting order.

For a set $A$ of at least two particles, let $\tau_{n,A}$ be the first time at which two particles of $A$ are at the same position in the coalescing system. For a single particle, $\tau_{n,\{i\}} = 0$ by convention. Fix $1 \le m \le n-1$. The branch $i$ is the part of the tree during which leaves $i, \dots, i+m-1$ form one lineage that has not yet merged with any other leaf. $L_{n,i,m}$ is the length of that time interval. The two edge branches are
$$L_{n,1,m} = \bigl(\tau_{n,\{m,m+1\}} - \tau_{n,\{1,m\}}\bigr)^+, \qquad L_{n,n-m+1,m} = \bigl(\tau_{n,\{n-m,n-m+1\}} - \tau_{n,\{n-m+1,n\}}\bigr)^+,$$
where $x^+ = \max(x,0)$. Also, $L_{n,i,m} = 0$ for $i \ge n-m+2$. The total length of the branches that support exactly $m$ leaves is $L_{n,m} = \sum_{i=1}^n L_{n,i,m}$. $\mathbb E$ denotes expectation.

**Proposition.** The two edge branches ($i = 1$ and $i = n-m+1$) have infinite mean, so $\mathbb E[L_{n,m}] = \infty$ in the linear case. That is, $\mathbb E[L_{n,1,m}] = \mathbb E[L_{n,n-m+1,m}] = \infty$.

## Sources

- Yubo Shuai, "The site frequency spectrum for coalescing Brownian motion", *Stochastic Processes and their Applications* 180 (2025), 104521, <https://doi.org/10.1016/j.spa.2024.104521>. Numbering as in the preprint arXiv:2308.07533v1, <https://arxiv.org/abs/2308.07533v1>: the paragraph after Proposition 1.1 (Section 1), which states it without proof.
