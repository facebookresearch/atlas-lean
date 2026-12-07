# Deep coalescence consensus is Pareto on clusters

This page concerns the deep coalescence consensus tree problem, which seeks species trees of minimum total deep coalescence cost for a tuple of gene trees on a common leaf set. It asks whether a cluster shared by all input gene trees must appear in every optimal species tree.

**Definitions.** For rooted binary trees $T$ (gene tree) and $S$ (species tree) on the same leaf set, with node set $V(T)$ and edge set $E(T)$, let $T_v$ be the subtree of $T$ rooted at $v$, let $\mathrm{Le}(T_v)$ be its set of leaves, and let $\mathrm{lca}_S(Y)$ be the least common ancestor in $S$ of a leaf set $Y$. The LCA mapping sends $v \in V(T)$ to $M_{T\rhd S}(v) = \mathrm{lca}_S(\mathrm{Le}(T_v))$, and for $X \subseteq Y$ let $\mathrm{pl}_S(X,Y)$ be the number of edges on the path from $\mathrm{lca}_S(Y)$ down to $\mathrm{lca}_S(X)$. Write $u<v$ when $u$ is a proper descendant of $v$. The **deep coalescence cost** is

$$DC(T,S) = \sum_{\{u,v\}\in E(T),\,u<v}\mathrm{pl}_S\big(\mathrm{Le}(T_u),\mathrm{Le}(T_v)\big),$$

equivalent to the number of extra lineages. The **deep coalescence consensus tree problem** takes gene trees $T_1,\dots,T_n$ on a common leaf set $L$ and asks for species trees $S$ on $L$ minimizing $\sum_{i=1}^n DC(T_i,S)$; these minimizers are its optimal species trees. The clusters of a tree are $\mathrm{Cl}(T) = \{\mathrm{Le}(T_v) : v\in V(T)\}$. A consensus problem is **Pareto on clusters** if for every instance and every optimal $S$, $\bigcap_{i=1}^n\mathrm{Cl}(T_i) \subseteq \mathrm{Cl}(S)$.

**Theorem.** The deep coalescence consensus tree problem is Pareto on clusters: every cluster present in all input gene trees is a cluster of every optimal species tree.

## Depends on

- [Dc](../lcareconciliation/dc.md)
- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

- [Dc](../lcareconciliation/dc.md)

## Expansion

Suppose a cluster $X$ belongs to every gene tree but not to $S$. Regroup $S$ by $X$: in the restriction $S'$ of $S$ to the complement of $X$, with its degree-two nodes kept, attach the root of $S|X$ to a shallowest degree-two node $w$ and suppress degree-two nodes, giving a tree $R$ in which $X$ is a clade. For a gene tree $T$, let $x = \mathrm{lca}_T(X)$, let $y \notin X$ be a leaf below another degree-two node of $S'$ and $z = \mathrm{lca}_T(X \cup \{y\})$, and partition the edges of $T$ into those below $x$, those on the path from $x$ to the root, those on the path from $y$ to $z$, and the rest. With $p = \mathrm{pl}_S(w, \mathrm{lca}_S(X)) + 1$, path-length lemmas show that the four parts contribute at least $p$, exactly $-p$, at least $1$ and at least $0$ to $DC(T,S) - DC(T,R)$, so $DC(T,S) - DC(T,R) \ge 1$ for every gene tree. Hence an optimal tree cannot omit $X$. Consequently all optimal species trees refine the strict consensus of the gene trees, so the search may be restricted to such refinements.

## Sources

- H. T. Lin, J. G. Burleigh, O. Eulenstein, "Consensus properties for the deep coalescence problem and their application for scalable tree search", BMC Bioinformatics 13(Suppl 10) (2012) S12, Theorem 1 (section "Main theorem"), <https://doi.org/10.1186/1471-2105-13-S10-S12>, PMCID PMC3382448.
