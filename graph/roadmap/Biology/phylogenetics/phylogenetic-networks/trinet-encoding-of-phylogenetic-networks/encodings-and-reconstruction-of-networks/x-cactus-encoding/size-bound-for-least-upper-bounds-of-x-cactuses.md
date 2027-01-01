# Size bound for least upper bounds of X-cactuses

This page concerns least upper bounds of finitely many $X$-cactuses in the contraction order, which serve for building consensus networks. It asks how many cut edges and cycles such a least upper bound can have, compared with the given $X$-cactuses.

**Setting.** An *$X$-cactus* is a connected graph in which every edge lies in at most one cycle (a cactus), together with a labeling of vertices by a finite set $X$ of taxa such that every vertex of degree at most two carries at least one label. An $X$-cactus is *trivial* if its graph is a single vertex, and a cycle of length $3$ is *tiny*.

Deleting a cut edge splits $X$ into a bipartition. Deleting the edges of a cycle splits $X$ into the label sets of the components hanging off the cycle, and the cycle orders these blocks cyclically, giving a *circular partition* of $X$. For an $X$-cactus $\mathcal N$, let $\mathcal C(\mathcal N)$ be the set of all circular partitions arising from the cut edges and cycles of $\mathcal N$ (a bipartition is a circular partition with two blocks), and let $|\mathcal C(\mathcal N)|$ be its number of elements.

A *contraction* of a non-trivial $X$-cactus either contracts an edge not on a tiny cycle (identifying its ends and merging their labels) or replaces a tiny cycle by a single vertex carrying the union of its labels and adjacent to all former neighbours of the cycle. For $X$-cactuses $\mathcal N$ and $\mathcal N'$, put $\mathcal N \le \mathcal N'$ when $\mathcal N$ is obtained from $\mathcal N'$ by a (possibly empty) sequence of contractions, up to isomorphism.

Let $m \ge 1$ and let $\mathcal N_1, \dots, \mathcal N_m$ be $X$-cactuses. An *upper bound* of them is an $X$-cactus $\mathcal N$ with $\mathcal N_i \le \mathcal N$ for every $i$. A *least upper bound* is an upper bound $\mathcal N$ such that no upper bound other than $\mathcal N$ is $\le \mathcal N$.

**Theorem.** Let the union below run over $i = 1, \dots, m$. A least upper bound $\mathcal N$ of $X$-cactuses $\mathcal N_1, \dots, \mathcal N_m$, when it exists, satisfies $|\mathcal C(\mathcal N)| \le \big|\bigcup_{i} \mathcal C(\mathcal N_i)\big|$.

## Remarks

The source's claims beyond the statement above. Upper bounds can be thought of as supernetworks for collections of networks (Francis–Huber–Moulton–Wu, Section 6), and greatest lower bounds as consensus networks (Francis–Huber–Moulton–Wu, Section 7).

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Encoding and ordering X-cactuses", Advances in Applied Mathematics 142 (2023), 102414, <https://doi.org/10.1016/j.aam.2022.102414>; numbering as in arXiv:2109.03183: Section 6, Theorem 6.1, Section 7.
