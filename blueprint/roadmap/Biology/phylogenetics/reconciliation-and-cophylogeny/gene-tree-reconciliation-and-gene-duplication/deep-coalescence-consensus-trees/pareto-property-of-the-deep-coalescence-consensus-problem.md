# Pareto property of the deep coalescence consensus problem

**Definitions.** For rooted binary trees $T$ (gene tree) and $S$ (species tree) on the same leaf set, the LCA mapping sends $v \in V(T)$ to $M_{T\rhd S}(v) = \mathrm{lca}_S(\mathrm{Le}(T_v))$, and for $X \subseteq Y$ let $\mathrm{pl}_S(X,Y)$ be the number of edges on the path from $\mathrm{lca}_S(Y)$ down to $\mathrm{lca}_S(X)$. The **deep coalescence cost** is

$$DC(T,S) = \sum_{\{u,v\}\in E(T),\,u<v}\mathrm{pl}_S\big(\mathrm{Le}(T_u),\mathrm{Le}(T_v)\big),$$

equivalent to the number of extra lineages. The **deep coalescence consensus tree problem** takes gene trees $T_1,\dots,T_n$ on a common leaf set $X$ and asks for species trees $S$ minimizing $\sum_i DC(T_i,S)$. The clusters of a tree are $\mathrm{Cl}(T) = \{\mathrm{Le}(T_v) : v\in V(T)\}$. A consensus problem is **Pareto on clusters** if for every instance and every optimal $S$, $\bigcap_i\mathrm{Cl}(T_i) \subseteq \mathrm{Cl}(S)$.

**Theorem.** The deep coalescence consensus tree problem is Pareto on clusters: every cluster present in all input gene trees is a cluster of every optimal species tree. Given any candidate species tree, a tree containing all consensus clusters and, if the candidate lacked one, with strictly smaller total deep coalescence cost can be computed in $O(nm + m^2)$ time for $m$ taxa (Algorithm 1).

## Depends on

- [Dc](../../../../not-yet-classified/lcareconciliation/dc.md)
- [Is LCAReconciliation](../../../../not-yet-classified/lcareconciliation/is-lcareconciliation.md)

## Expansion

Suppose a cluster $X$ belongs to every gene tree but not to $S$. Regroup $S$ by $X$: in the restriction $S'$ of $S$ to the complement of $X$, with its degree-two nodes kept, attach the root of $S|X$ to a shallowest degree-two node $w$ and suppress degree-two nodes, giving a tree $R$ in which $X$ is a clade. For a gene tree $T$, let $x = \mathrm{lca}_T(X)$, let $y \notin X$ be a leaf below another degree-two node of $S'$ and $z = \mathrm{lca}_T(X \cup \{y\})$, and partition the edges of $T$ into those below $x$, those on the path from $x$ to the root, those on the path from $y$ to $z$, and the rest. With $p = \mathrm{pl}_S(w, \mathrm{lca}_S(X)) + 1$, path-length lemmas show that the four parts contribute at least $p$, exactly $-p$, at least $1$ and at least $0$ to $DC(T,S) - DC(T,R)$, so $DC(T,S) - DC(T,R) \ge 1$ for every gene tree. Hence an optimal tree cannot omit $X$. Consequently all optimal species trees refine the strict consensus of the gene trees, so the search may be restricted to such refinements.

## Sources

- H. T. Lin, J. G. Burleigh, O. Eulenstein, "Consensus properties for the deep coalescence problem and their application for scalable tree search", BMC Bioinformatics 13(Suppl 10) (2012) S12, Definitions 1–7, Lemmas 1–5, Theorem 1 and Algorithm 1, <https://doi.org/10.1186/1471-2105-13-S10-S12>, PMCID PMC3382448.
