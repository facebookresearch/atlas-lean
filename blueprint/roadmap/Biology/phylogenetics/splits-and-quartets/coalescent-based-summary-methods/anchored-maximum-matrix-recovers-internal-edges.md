# Anchored maximum matrix recovers internal edges

For each pair of leaves, one can take the largest rescaled anchored distance over all anchor pairs. This gives one more distance matrix on the whole leaf set. This page asks which tree that matrix describes and which of the tree's branch lengths it keeps.

Let $T$ be a tree on leaf set $\mathcal{L}$ with positive internal branch lengths and additive distance matrix $D_T$, where $D_T[x,y]$ is the sum of the edge lengths on the path between leaves $x$ and $y$. A distance matrix is *additive* when it is the distance matrix of a tree in this way, and that tree is unique. An *internal branch* is an edge of $T$ that is not incident to a leaf. For a quartet $Q = \{a,b,u,v\}$ let $\tau(Q)$ be its quartet length (the length of the internal path of $T|_Q$, the tree $T$ restricted to $Q$) and write $ab.uv \in \mathcal{Q}_T$ when $T|_Q$ has topology $ab|uv$, where $\mathcal{Q}_T$ is the set of quartet trees induced by $T$. Fix constants $\alpha, \beta > 0$ and an increasing function $f$ with $0 < f(x) < \beta$ for $x > 0$.

For two *anchor* leaves $u, v$ and $a, b \in \mathcal{L} \setminus \{u,v\}$, the double anchored distance is

$$D'_{uv}[a,b] = \begin{cases} \beta + \alpha\, \tau(\{a,b,u,v\}), & ab.uv \notin \mathcal{Q}_T,\\ \beta - f\big(\tau(\{a,b,u,v\})\big), & ab.uv \in \mathcal{Q}_T.\end{cases}$$

**Theorem.** The all-pairs anchored maximum distance matrix $D''[a,b] = \max_{u,v \in \mathcal{L}\setminus\{a,b\}} \max\big(0, (D'_{uv}[a,b] - \beta)/\alpha\big)$ is additive and has the topology and the internal branch lengths of $T$.

## Depends on

- [Split decomposition of a tree metric](../../distance-methods/neighbor-joining/dist-eq-sum-darts.md)

## Proof depends on

None.

## Expansion

For $D''$, any two non-sister leaves $a,b$ admit anchors for which $ab|uv$ is not the quartet topology and the quartet length equals $d_T(a,b) = D_T[a,b]$ minus the two terminal branches.

## Sources

- E. Sayyari, S. Mirarab, "Anchoring quartet-based phylogenetic distances and applications to species tree reconstruction", BMC Genomics 17 (Suppl. 10) (2016) 783, Theorem 2, <https://doi.org/10.1186/s12864-016-3098-z>, PMCID PMC5123309.
