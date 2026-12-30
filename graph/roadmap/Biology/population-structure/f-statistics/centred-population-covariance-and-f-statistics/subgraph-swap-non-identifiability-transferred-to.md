# Subgraph swaps that preserve f-statistics

Let $G$ be an admixture graph: a finite directed acyclic graph with one root, in which every non-root node $v$ has parent edges $e$ with admixture proportions $\gamma_e\ge0$ summing to $1$ (a single parent edge with $\gamma_e=1$ at a tree node), and whose leaves are labelled populations. A [drift model](../patterson-s-f-statistics/drift-model.md) on $G$ assigns a root frequency $r$ and to every edge $e$ a square-integrable increment $\delta_e$ on a measure space $(\Omega,\mu)$, the increments mutually orthogonal with $\int\delta_e^2\,d\mu=\ell_e$, and node frequencies

$$p_{\mathrm{root}}=r,\qquad p_v=\sum_{e=(u\to v)}\gamma_e\,(p_u+\delta_e).$$

A *single-entry hybrid-closed subgraph* $A$ of $G$ is a set of nodes with a distinguished entry node $u\in A$ such that no node of $A\setminus\{u\}$ is the root and every parent of every node of $A\setminus\{u\}$ lies in $A$ (so the root can lie in $A$ only as the entry node $u$); its edges are the edges joining two nodes of $A$. Its boundary $\partial A$ consists of $u$ and the nodes of $A$ that are leaves or have an outgoing edge leaving $A$. For $a\in A$, induction along $A$ gives $p_a-p_u=\sum_{e\in E(A)}w_A(a,e)\,\delta_e$, where $w_A(a,e)$ is the total proportion of the paths from $u$ to $a$ through $e$. The *boundary covariance* of $A$ is

$$\Gamma_A(a,b)=\int(p_a-p_u)(p_b-p_u)\,d\mu=\sum_{e\in E(A)}w_A(a,e)\,w_A(b,e)\,\ell_e\qquad(a,b\in\partial A).$$

**Swap lemma.** Let $G_1$ and $G_2$ carry drift models that coincide outside single-entry hybrid-closed subgraphs $A_1\subseteq G_1$ and $A_2\subseteq G_2$ with the same entry node and the same boundary $\partial A$: the same nodes, edges, proportions and lengths outside $A_1$ and $A_2$, including the edges between $\partial A$ and the rest of the graph. If $\Gamma_{A_1}=\Gamma_{A_2}$ on $\partial A\times\partial A$, then the two models have the same [f2](../patterson-s-f-statistics/f2.md) at every pair of leaves. Hence they are [f-equivalent](f-equivalence-classes-of-drift-models.md): their centred leaf covariances and all f3 and f4 statistics agree.

**A 3-cycle instance.** Let $A_1$ have nodes $u,v,h$ and edges $u\to v$, $u\to h$, $v\to h$ of lengths $x,y,z$, where $h$ is an admixture node taking proportion $\gamma_1$ from $u$ and $\gamma_2=1-\gamma_1$ from $v$, and $v,h$ have edges leaving $A_1$ or are leaves. Let $A_2$ be the tree with nodes $u,w,v,h$ and edges $u\to w$, $w\to v$, $w\to h$ of lengths

$$s=\gamma_2x,\qquad a'=\gamma_1x,\qquad b'=\gamma_1^2y+\gamma_2^2z-\gamma_1\gamma_2x .$$

Both give $\Gamma(v,v)=x$, $\Gamma(v,h)=\gamma_2x$ and $\Gamma(h,h)=\gamma_1^2y+\gamma_2^2(x+z)$, so whenever $b'\ge0$ the graph with the 3-cycle and the graph with one fewer admixture node are f-equivalent. For example, $\gamma_1=\gamma_2=1/2$ and $x=y=z=1$ give the tree lengths $s=a'=1/2$ and $b'=1/4$. The pendant length $b'$ differs from Xu and Ané's average-distance adjustment $\gamma_1y+\gamma_2z$, because [f2 squares the lineage weights while the average distance does not](f2-drift-metric-versus-network-average-distance.md).

## Depends on

- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)
- [Which drift models have the f-statistics of a star tree](f-equivalence-classes-of-drift-models.md)
- [Centred leaf covariance](centred-cov.md)
- [f3 statistic](../patterson-s-f-statistics/f3.md)
- [f4 statistic](../patterson-s-f-statistics/f4.md)

## Proof depends on

- [f2 in the drift model](../patterson-s-f-statistics/f2-freq.md)
- [f-statistics determine exactly the centred leaf covariance](f2-eq-iff-centred-cov-eq.md)
- [f2, independent-lineage distance and average network distance differ on admixture graphs](f2-drift-metric-versus-network-average-distance.md)
- [Bilinearity of the second moment of drift increments](../patterson-s-f-statistics/integral-sum-mul-sum.md)
- [When a subgraph swap preserves f2 in every surrounding graph](boundary-data-for-f2-preserving-swaps.md)
- [Population frequencies are square integrable](../patterson-s-f-statistics/mem-lp-freq.md)
- [f3 in terms of f2](../patterson-s-f-statistics/f3-eq-f2.md)
- [f4 in terms of f2](../patterson-s-f-statistics/f4-eq-f2.md)
- [Drift lengths are nonnegative](../patterson-s-f-statistics/len-nonneg.md)
- [Drift model on the edge set with given weights and lengths](../../admixture-graph-models/identifiability-of-admixture-graph-edge-lengths/of-len.md)

## Expansion

- The equivalence, under parent closure, between $u$ being the sole input of $A$ and $\mathrm{root}(G)\notin A\setminus\{u\}$.
- The single-input factorization of leaf weights on internal edges through the last boundary vertex on each path, including the empty suffix at a leaf in $A$.

## Sources

- J. Xu and C. Ané, *Identifiability of local and global features of phylogenetic networks from average distances*, arXiv:2110.11814v2 (2022), <https://arxiv.org/pdf/2110.11814>, Sec. 3.2, Lemma 15 (subgraph swap) and Proposition 6 (3-cycles), stated there for average distances. The transfer to f2 and the explicit pair above are derived here.
- ATLAS, `library/Domains/Biology/PopulationGenetics/FStatistics.lean` (`DriftModel`, `f3`, `f4`) and `FStatisticsCovariance.lean` (`centredCov`), for the drift and leaf-statistic conventions. The boundary criterion for several inputs is derived here.
