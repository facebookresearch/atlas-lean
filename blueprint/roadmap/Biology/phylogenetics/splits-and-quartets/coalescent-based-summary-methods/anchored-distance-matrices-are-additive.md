# Anchored distance matrices are additive

Anchoring picks two leaves of a tree and turns the topologies and internal lengths of the quartets that contain them into distances between the other leaves. This page asks whether such anchored distances, and their sums over anchors, are additive and which tree they describe.

Let $T$ be a tree on leaf set $\mathcal{L}$ with positive internal branch lengths and additive distance matrix $D_T$, where $D_T[x,y]$ is the sum of the edge lengths on the path between leaves $x$ and $y$. A distance matrix is *additive* when it is the distance matrix of a tree in this way, and that tree is unique. For $\mathcal{L}' \subseteq \mathcal{L}$, $T|_{\mathcal{L}'}$ denotes $T$ restricted to the leaf set $\mathcal{L}'$. For a quartet $Q = \{a,b,u,v\}$ let $\tau(Q)$ be its quartet length (the length of the internal path of $T|_Q$) and write $ab.uv \in \mathcal{Q}_T$ when $T|_Q$ has topology $ab|uv$, where $\mathcal{Q}_T$ is the set of quartet trees induced by $T$. Fix constants $\alpha, \beta > 0$ and an increasing function $f$ with $0 < f(x) < \beta$ for $x > 0$.

For two *anchor* leaves $u, v$ and $a, b \in \mathcal{L} \setminus \{u,v\}$, the double anchored distance is

$$D'_{uv}[a,b] = \begin{cases} \beta + \alpha\, \tau(\{a,b,u,v\}), & ab.uv \notin \mathcal{Q}_T,\\ \beta - f\big(\tau(\{a,b,u,v\})\big), & ab.uv \in \mathcal{Q}_T,\end{cases}$$

with single-anchored $D'_v[a,b] = \sum_{u \ne a,b,v} D'_{uv}[a,b]$ and all-pairs anchored $D'[a,b] = \sum_{v \ne a,b}\sum_{u \ne a,b,v} D'_{uv}[a,b]$, where the sums run over leaves $u, v \in \mathcal{L}$.

**Theorem.** For arbitrary anchors $u, v \in \mathcal{L}$, $D'_{uv}$ is an additive distance matrix on $\mathcal{L} \setminus \{u,v\}$ whose tree is topologically identical to $T|_{\mathcal{L}\setminus\{u,v\}}$; likewise $D'_v$ and $D'$ are additive on $\mathcal{L}\setminus\{v\}$ and $\mathcal{L}$ with the topologies of $T|_{\mathcal{L}\setminus\{v\}}$ and $T$.

## Depends on

- [Split decomposition of a tree metric](../../distance-methods/neighbor-joining/dist-eq-sum-darts.md)

## Proof depends on

- [Split decomposition of a tree metric](../../distance-methods/neighbor-joining/dist-eq-sum-darts.md)

## Expansion

The theorem lets any consistent estimator of quartet topologies and quartet lengths be turned into pairwise distances whose tree is correct, even though the branch lengths are distorted.

## Sources

- E. Sayyari, S. Mirarab, "Anchoring quartet-based phylogenetic distances and applications to species tree reconstruction", BMC Genomics 17 (Suppl. 10) (2016) 783, Theorem 1, <https://doi.org/10.1186/s12864-016-3098-z>, PMCID PMC5123309.
