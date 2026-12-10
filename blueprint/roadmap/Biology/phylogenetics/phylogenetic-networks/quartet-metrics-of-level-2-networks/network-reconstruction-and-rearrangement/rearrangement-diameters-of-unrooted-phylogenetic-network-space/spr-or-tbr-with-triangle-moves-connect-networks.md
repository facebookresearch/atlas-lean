# SPR or TBR with triangle moves connect networks

Networks of different tiers on the same leaf set can be compared with moves that stay in a tier and moves that change the tier by one. This page answers whether SPR moves, or TBR moves, together with triangle operations can turn every network into every other.

**Setting.** An (unrooted, binary) **phylogenetic network** on a leaf set $X$ with $\ell = |X| \ge 3$ is a connected graph whose vertices have degree 1 or 3, the degree-1 vertices bijectively labelled by $X$. If $N$ has $n$ vertices, then $n = 2(\ell + i - 1)$ for an integer $i \ge 0$, the **tier** (reticulation number) of $N$. Let $\mathcal N_i(X)$ be the set of tier-$i$ networks. The set of all networks on $X$ is $\bigcup_i \mathcal N_i(X)$, the union of the tiers over all $i \ge 0$. It is connected by a set of moves when every network on $X$ can be turned into every other by a finite sequence of those moves. For an edge $e=\{v,w\}$ with $v$ of degree $3$ whose other two neighbours $v_1,v_2$ are not adjacent, an *SPR* on $e$ deletes $e$, suppresses $v$, and joins $w$ by a new edge to a vertex subdividing an edge not incident to $w$, which must lie in the component not containing $w$ if $e$ is a cut-edge (an edge whose removal disconnects the graph). If in addition $w$ has degree $3$ and its other two neighbours $w_1,w_2$ are not adjacent, a *TBR* on $e$ deletes $e$, suppresses $v$ and $w$, and adds an edge between subdivision vertices of two edges $e_1,e_2$, which must lie in different components if $e$ is a cut-edge.

**Proposition.** On a fixed leaf set $X$, the whole space $\bigcup_i \mathcal N_i(X)$ is connected by SPR moves together with triangle operations that blow a degree-3 vertex up into a 3-cycle or collapse one, and also by TBR moves with these same operations.

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Bounds for phylogenetic network space metrics", arXiv:1702.05609 (2017), Corollary 2.3, <https://doi.org/10.48550/arXiv.1702.05609>. Published version: Journal of Mathematical Biology 76 (2017) 1229–1248, <https://doi.org/10.1007/s00285-017-1171-0>.
