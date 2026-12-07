# Fixed-parameter algorithm for MPRST-SD

This page is about reconciling a forest of gene trees with a species tree, where duplications in one species node can be grouped into segmental events, at a cost $\delta$ per segmental duplication and $\lambda$ per loss. It asks how fast a minimum-cost reconciliation can be found when the cost ratio and the number of segmental duplications are small.

**Setting.** Let $S$ be a rooted binary species tree and $\mathcal G$ a forest of rooted binary gene trees whose leaves are labelled by species. For nodes $x, y$ of $S$, write $y \le x$ when $y$ is $x$ or a descendant of $x$. Two nodes are incomparable when neither is below the other, and $\mathrm{LCA}_S(x, y)$ is their lowest common ancestor in $S$. A reconciliation $\alpha$ maps every gene node $u$ to a species node $\alpha_r(u)$ and an event $\alpha_e(u) \in \{S, D, C\}$ (speciation, duplication, contemporary leaf) such that leaves map to their species, a speciation $u$ with children $u_1, u_2$ has $\alpha_r(u) = \mathrm{LCA}_S(\alpha_r(u_1), \alpha_r(u_2))$ with $\alpha_r(u_1), \alpha_r(u_2)$ incomparable, and a duplication satisfies $\alpha_r(u) \ge \alpha_r(u_1), \alpha_r(u_2)$ (evolution cannot go back in time). For $y \le x$ in $S$ let $\mathrm{dist}(x,y)$ be the number of arcs on the path from $x$ to $y$. The number of losses at an internal node $u$ with children $u_1, u_2$ is

$$l_\alpha(u) = \mathrm{dist}(\alpha_r(u), \alpha_r(u_1)) + \mathrm{dist}(\alpha_r(u), \alpha_r(u_2)) - 2\,[\alpha_e(u) = S],$$

that is, the two distances minus $2$ at a speciation and their plain sum at a duplication, and the number of losses of $\alpha$ is $l(\alpha) = \sum_u l_\alpha(u)$ over the internal nodes $u$ of $\mathcal G$.

**Segmental duplication count.** For $s \in V(S)$ let $G[\alpha, s]$ be the forest induced by the duplications mapped to $s$, ordered by the ancestor relation of $\mathcal G$. Duplications in one segmental event must be pairwise incomparable, and the minimum number of segmental events explaining them is the minimum number of antichains covering $G[\alpha,s]$. This equals its height $h_\alpha(s)$, the largest number of nodes on a chain of nodes of $G[\alpha,s]$ each an ancestor of the next. Define $\hat d(\alpha) = \sum_{s} h_\alpha(s)$, the number of segmental duplications of $\alpha$, and, for costs $\delta$ (duplication) and $\lambda$ (loss),

$$\mathrm{cost}_{SD}(\mathcal G, S, \alpha) = \delta\, \hat d(\alpha) + \lambda\, l(\alpha).$$

The problem MPRST-SD asks for a reconciliation minimizing this cost. Below, $d$ is a bound on the number of segmental duplications, $n$ is the size of the input $(\mathcal G, S)$, and $\lceil x \rceil$ is the smallest integer at least $x$.

**Theorem.** (Fixed-parameter tractability.) For $\delta > \lambda > 0$ and $d > 0$, if some reconciliation of minimum $\mathrm{cost}_{SD}$ (over all reconciliations) has $\hat d(\alpha) \le d$, then such a reconciliation can be found in time $O\big(\lceil \delta/\lambda\rceil^{d} \cdot n \cdot \delta/\lambda\big)$, where $n$ is the input size.

The source assumes $\delta > \lambda > 0$ for this algorithm; the bound is not claimed for $\delta \le \lambda$ (where $n \cdot \delta/\lambda$ can be below $n$).

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)
- [Mirsky's theorem](../../../../../Combinatorics/partially-ordered-sets/mirsky-s-theorem/mirsky-dual.md)

## Proof depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Expansion

Changing a feasible duplication into a speciation never increases cost, so optimal reconciliations take speciations wherever allowed. The **shift-down lemma** quantifies the trade-off: remapping a node one level lower along its path saves at least one loss per level, so if a minimal unresolved node were placed more than $\lceil \delta/\lambda\rceil$ ancestors above its lowest possible image $\mu_\alpha(v)$, moving it down would save more than $\delta$ in losses while adding at most one segmental duplication. This bounds the branching factor of a bottom-up search by $\lceil\delta/\lambda\rceil$, and each branch either adds a segmental duplication or is forced, giving the FPT bound.

## Sources

- R. Dondi, M. Lafond, C. Scornavacca, "Reconciling multiple genes trees via segmental duplications and losses", Algorithms for Molecular Biology 14:7 (2019), Theorem 4, <https://doi.org/10.1186/s13015-019-0139-6>, PMCID PMC6425616.
