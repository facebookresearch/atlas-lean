# Expected interior branch length on the line

This page is about the genealogical tree of coalescing Brownian motion on the line, started from $n$ equally spaced particles. It asks for the expected length of the branch that supports a given run of $m$ consecutive leaves, when that run touches neither end of the sample.

**Setting.** For a range expansion in the plane, coalescing Brownian motion models the angular positions of the ancestral lineages of a sample. In the linear case, start $n$ particles at $1/n, 2/n, \dots, n/n$ in $\mathbb R$. They move as independent standard Brownian motions until two meet. At that point they merge and continue as one. The trajectories form a genealogical tree of the $n$ sampled individuals. Its leaves $1, \dots, n$ are the particles in their starting order.

For a set $A$ of at least two particles, let $\tau_{n,A}$ be the first time at which two particles of $A$ are at the same position in the coalescing system. For a single particle, $\tau_{n,\{i\}} = 0$ by convention. Fix $1 \le m \le n-1$. The branch supporting the $m$ consecutive leaves starting at leaf $i$ is the part of the tree during which leaves $i, i+1, \dots, i+m-1$ form one lineage that has not yet merged with any other leaf. Its length $L_{n,i,m}$ is the length of that time interval. For $2 \le i \le n-m$,
$$L_{n,i,m} = \bigl(\tau_{n,\{i-1,i\}} \wedge \tau_{n,\{i+m-1,i+m\}} - \tau_{n,\{i,i+m-1\}}\bigr)^+,$$
where $a \wedge b = \min(a,b)$ and $x^+ = \max(x,0)$. $\mathbb E$ denotes expectation.

**Proposition.** In the linear case, for $2 \le i \le n-m$, the expected length of the branch supporting the $m$ consecutive leaves starting at leaf $i$ is exactly $1/n^2$, that is, $\mathbb E[L_{n,i,m}] = 1/n^2$.

## Expansion

In one dimension a block of leaves can only be ancestral to a contiguous set of sample positions. So a branch supporting $m$ leaves corresponds to a run of $m$ consecutive particles that have coalesced among themselves before either outer neighbour joins them. Its length is the time between the internal coalescence of the run and its merger with a neighbour. That time is controlled by exit times of planar Brownian motion from cones (tail exponent $\pi/(2\theta_{\rm cone})$ for a cone of angle $\theta_{\rm cone}$). It is also controlled by the identity $\mathbb E[T_a \wedge T_{-b}] = ab$ for one-dimensional Brownian motion, where $T_x$ is the hitting time of $x$. Brownian scaling by the spacing $1/n$ gives expected length $1/n^2$ per interior run.

## Sources

- Yubo Shuai, "The site frequency spectrum for coalescing Brownian motion", *Stochastic Processes and their Applications* 180 (2025), 104521, <https://doi.org/10.1016/j.spa.2024.104521>. Numbering as in the preprint arXiv:2308.07533v1, <https://arxiv.org/abs/2308.07533v1>: Proposition 1.1 (Section 1).
