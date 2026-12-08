# Site frequency spectrum law of large numbers

This page is about the genealogical tree of $n$ sampled individuals whose ancestral lineages follow coalescing Brownian motion on the line or on the circle. It asks how the total length of the branches that support exactly $m$ leaves behaves for fixed $m$ as the sample size $n$ grows. That length sets the site frequency spectrum.

**Model.** For a range expansion in the plane, coalescing Brownian motion models the angular positions of the ancestral lineages of a sample. Let $E = \mathbb R$ (linear case) or $E = \mathbb S^1$ (circular case). Start $n$ particles at $1/n, 2/n, \dots, n/n$ (linear) or at $e^{2\pi ik/n}$, $k = 1,\dots,n$ (circular). They move as independent standard Brownian motions $W$ (on the circle, $e^{2\pi iW}$) until two meet. At that point they merge and continue as one. The trajectories form a genealogical tree of the $n$ sampled individuals. For $1 \le m \le n-1$, let $L_{n,m}$ be the total length of the branches of this tree that support exactly $m$ leaves. Suppose mutations follow the infinite-sites model at rate $\theta$ per unit length. Then, conditional on the tree, the number of mutations carried by exactly $m$ sampled individuals (the site frequency spectrum) is Poisson with mean $\theta L_{n,m}$.

In formulas, for a set $A$ of at least two particles, let $\tau_{n,A}$ be the first time at which two particles of $A$ are at the same position. For a single particle, $\tau_{n,\{i\}} = 0$. Let $L_{n,i,m}$ be the length of the time during which leaves $i, \dots, i+m-1$ form one lineage that has not merged with any other leaf. Then $L_{n,m} = \sum_{i=1}^n L_{n,i,m}$. In the linear case,
$$L_{n,i,m} = \bigl(\tau_{n,\{i-1,i\}} \wedge \tau_{n,\{i+m-1,i+m\}} - \tau_{n,\{i,i+m-1\}}\bigr)^+ \quad\text{for } 2 \le i \le n-m.$$
The edge terms are $L_{n,1,m} = (\tau_{n,\{m,m+1\}} - \tau_{n,\{1,m\}})^+$ and $L_{n,n-m+1,m} = (\tau_{n,\{n-m,n-m+1\}} - \tau_{n,\{n-m+1,n\}})^+$. Also, $L_{n,i,m} = 0$ for $i \ge n-m+2$. In the circular case, indices are read modulo $n$, and the first formula holds for every $1 \le i \le n$. Here $a \wedge b = \min(a,b)$ and $x^+ = \max(x,0)$.

**Theorem (weak law of large numbers).** In both the linear and circular cases, for every fixed $m \ge 1$,

$$nL_{n,m} \longrightarrow 1 \quad\text{in probability as } n \to \infty.$$

So the typical spatial site frequency spectrum is asymptotically **flat**. For each fixed $m$, the conditional mean $\theta L_{n,m}$ of the number of mutations in class $m$ satisfies $n\,\theta L_{n,m} \to \theta$ in probability. Under Kingman's coalescent, by contrast, the expected spectrum decays as $\theta/m$. The convergence is in probability only. It says nothing about the unconditional mean, which is infinite in the linear case.

## Expansion

In one dimension a block of leaves can only be ancestral to a contiguous set of sample positions. So a branch supporting $m$ leaves corresponds to a run of $m$ consecutive particles that have coalesced among themselves before either outer neighbour joins them. Brownian scaling by the spacing $1/n$ gives expected length $1/n^2$ per interior run. There are about $n$ interior runs, so the interior part of $L_{n,m}$ has mean $(n-m-1)/n^2 \sim 1/n$. Concentration of the interior part follows from two steps. First, runs far apart are coupled with independent copies, because contributions from distant runs decorrelate. Second, the runs within $n^{1/3+\epsilon}$ of the ends contribute $o(1/n)$ in probability, and these include the two edge branches of infinite mean. The circular case is coupled to the linear one.

## Sources

- Yubo Shuai, "The site frequency spectrum for coalescing Brownian motion", *Stochastic Processes and their Applications* 180 (2025), 104521, <https://doi.org/10.1016/j.spa.2024.104521>. Numbering as in the preprint arXiv:2308.07533v1, <https://arxiv.org/abs/2308.07533v1>: Theorem 1.1 (Section 1).
