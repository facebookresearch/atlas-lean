# Deep coalescence consensus clusters builder

This page concerns improving a candidate solution of the deep coalescence consensus tree problem. It is about Algorithm 1 (DCConsensusClustersBuilder), which regroups a candidate species tree by each cluster common to all gene trees that the candidate lacks, and it asks what that algorithm returns and how long it takes.

**Definitions.** For rooted binary trees $T$ (gene tree) and $S$ (species tree) on the same leaf set, with node set $V(T)$ and edge set $E(T)$, let $T_v$ be the subtree of $T$ rooted at $v$, let $\mathrm{Le}(T_v)$ be its set of leaves, and let $\mathrm{lca}_S(Y)$ be the least common ancestor in $S$ of a leaf set $Y$. The LCA mapping sends $v \in V(T)$ to $M_{T\rhd S}(v) = \mathrm{lca}_S(\mathrm{Le}(T_v))$, and for $X \subseteq Y$ let $\mathrm{pl}_S(X,Y)$ be the number of edges on the path from $\mathrm{lca}_S(Y)$ down to $\mathrm{lca}_S(X)$. Write $u<v$ when $u$ is a proper descendant of $v$. The **deep coalescence cost** is

$$DC(T,S) = \sum_{\{u,v\}\in E(T),\,u<v}\mathrm{pl}_S\big(\mathrm{Le}(T_u),\mathrm{Le}(T_v)\big),$$

equivalent to the number of extra lineages. The **deep coalescence consensus tree problem** takes gene trees $T_1,\dots,T_n$ on a common leaf set $L$ of $m$ taxa and asks for species trees $S$ on $L$ minimizing the total deep coalescence cost $\sum_{i=1}^n DC(T_i,S)$. A candidate species tree is any rooted binary tree on $L$. The clusters of a tree are $\mathrm{Cl}(T) = \{\mathrm{Le}(T_v) : v\in V(T)\}$, and the consensus clusters are the members of $C = \bigcap_{i=1}^n\mathrm{Cl}(T_i)$, the clusters present in all input gene trees.

For a tree $S$ on $L$ and a cluster $X \subset L$, let $S'$ be the restriction of $S$ to the complement $L \setminus X$ with its degree-two nodes kept (the minimal connected subtree of $S$ that contains the root and $L \setminus X$), and let $S|X$ be the restriction of $S$ to $X$ with degree-two nodes suppressed. A shallowest degree-two node of $S'$ is a degree-two node of $S'$ with the fewest edges on its path to the root. **Regrouping** $S$ by $X$ on a degree-two node $w$ of $S'$ attaches the root of $S|X$ to $w$ and suppresses degree-two nodes, giving a tree in which $X$ is a clade. **Algorithm 1** (DCConsensusClustersBuilder) takes $T_1,\dots,T_n$ and a candidate species tree $S$, sets $R \leftarrow S$, computes $C$, and, for each $X \in C$ that is not a cluster of $R$, replaces $R$ by the regrouping of $R$ by $X$ on a shallowest degree-two node of $R'$. It returns $R$.

**Theorem.** Given any candidate species tree, a tree containing all consensus clusters and, if the candidate lacked one, with strictly smaller total deep coalescence cost can be computed in $O(nm + m^2)$ time for $m$ taxa (Algorithm 1).

## Depends on

- [Dc](../lcareconciliation/dc.md)
- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

- [Dc](../lcareconciliation/dc.md)
- [Deep coalescence consensus is Pareto on clusters](deep-coalescence-consensus-is-pareto-on-clusters.md)

## Expansion

Suppose a cluster $X$ belongs to every gene tree but not to $S$. Regroup $S$ by $X$: in the restriction $S'$ of $S$ to the complement of $X$, with its degree-two nodes kept, attach the root of $S|X$ to a shallowest degree-two node $w$ and suppress degree-two nodes, giving a tree $R$ in which $X$ is a clade. For a gene tree $T$, let $x = \mathrm{lca}_T(X)$, let $y \notin X$ be a leaf below another degree-two node of $S'$ and $z = \mathrm{lca}_T(X \cup \{y\})$, and partition the edges of $T$ into those below $x$, those on the path from $x$ to the root, those on the path from $y$ to $z$, and the rest. With $p = \mathrm{pl}_S(w, \mathrm{lca}_S(X)) + 1$, path-length lemmas show that the four parts contribute at least $p$, exactly $-p$, at least $1$ and at least $0$ to $DC(T,S) - DC(T,R)$, so $DC(T,S) - DC(T,R) \ge 1$ for every gene tree.

## Sources

- H. T. Lin, J. G. Burleigh, O. Eulenstein, "Consensus properties for the deep coalescence problem and their application for scalable tree search", BMC Bioinformatics 13(Suppl 10) (2012) S12, Algorithm 1 and its correctness and time analysis (section "Algorithm for improving a candidate solution"), <https://doi.org/10.1186/1471-2105-13-S10-S12>, PMCID PMC3382448.
