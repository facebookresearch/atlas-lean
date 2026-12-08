# Equality of four tree-based proximity measures

This page compares four ways to measure how far a proper unrooted phylogenetic network is from being tree-based. They use the leaves of spanning trees, added leaves, ordered path partitions and the tier of support networks. It asks how these four measures relate to each other.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$, $|X|\ge2$, is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. $V(N)$ is its vertex set, and $V^1(T)$ is the set of degree-$1$ vertices (leaves) of a graph $T$. $N$ is *proper* if every connected component left after removing a cut edge or a cut vertex of $N$ contains a leaf. $N$ is *tree-based* if it has a spanning tree whose leaves are exactly $X$ (a support tree). A *support network* of $N$ is a connected subgraph of $N$ that contains all vertices of $N$ and whose leaf set is $X$. The *tier* of a connected graph is the minimal number of edges whose deletion turns it into a tree. Define:
1. $\ell(N)=\min\{|V^1(T)\setminus X|: T\text{ a spanning tree of }N\}$, the minimum number of non-taxon leaves of a spanning tree;
2. $t(N)$, the minimum number of new leaves that must be attached to edges of $N$ to make it tree-based;
3. $p(N)=k'-|X|+1$, where $k'$ is the minimum length of a sequence of paths $(\pi_1,\dots,\pi_{k'})$ partitioning $V(N)$ such that for $i\ge2$ an endpoint of $\pi_i$ is adjacent to some earlier path;
4. $\tau(N)$, the minimum tier of a support network contained in $N$ (a tier-$0$ support network is a support tree).

**Theorem.** For every proper unrooted phylogenetic network $N$ with $|X|\ge2$,

$$\ell(N)=p(N)=t(N)=\tau(N).$$

In particular $N$ is tree-based iff this common value is $0$.

## Expansion

The proof is the cycle of inequalities $\ell\le p\le t\le\tau\le\ell$. Attaching the paths of a path partition one at a time to the first path gives a spanning tree with at most $p(N)+|X|$ leaves; a support tree of the network with $t(N)$ added leaves splits into paths between leaves; and a spanning tree with $\ell(N)$ extra leaves yields a support network whose tier counts those leaves. Since deciding whether an unrooted network is tree-based is NP-complete, so is computing any of the four equal measures.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Theorem 3.2, <https://doi.org/10.48550/arXiv.1906.06163>.
