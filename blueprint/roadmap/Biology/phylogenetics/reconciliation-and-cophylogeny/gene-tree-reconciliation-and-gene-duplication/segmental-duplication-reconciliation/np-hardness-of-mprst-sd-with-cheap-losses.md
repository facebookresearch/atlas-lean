# NP-hardness of MPRST-SD with cheap losses

This page is about the complexity of reconciling a forest of gene trees with a species tree, where duplications in one species node can be grouped into segmental events, at a cost $\delta$ per segmental duplication and $\lambda$ per loss. It asks how hard the problem is when losses are free or much cheaper than duplications.

**Setting.** Let $S$ be a rooted binary species tree and $\mathcal G$ a forest of rooted binary gene trees whose leaves are labelled by species. For nodes $x, y$ of $S$, write $y \le x$ when $y$ is $x$ or a descendant of $x$. Two nodes are incomparable when neither is below the other, and $\mathrm{LCA}_S(x, y)$ is their lowest common ancestor in $S$. A reconciliation $\alpha$ maps every gene node $u$ to a species node $\alpha_r(u)$ and an event $\alpha_e(u) \in \{S, D, C\}$ (speciation, duplication, contemporary leaf) such that leaves map to their species, a speciation $u$ with children $u_1, u_2$ has $\alpha_r(u) = \mathrm{LCA}_S(\alpha_r(u_1), \alpha_r(u_2))$ with $\alpha_r(u_1), \alpha_r(u_2)$ incomparable, and a duplication satisfies $\alpha_r(u) \ge \alpha_r(u_1), \alpha_r(u_2)$ (evolution cannot go back in time). For $y \le x$ in $S$ let $\mathrm{dist}(x,y)$ be the number of arcs on the path from $x$ to $y$. The number of losses at an internal node $u$ with children $u_1, u_2$ is

$$l_\alpha(u) = \mathrm{dist}(\alpha_r(u), \alpha_r(u_1)) + \mathrm{dist}(\alpha_r(u), \alpha_r(u_2)) - 2\,[\alpha_e(u) = S],$$

that is, the two distances minus $2$ at a speciation and their plain sum at a duplication, and the number of losses of $\alpha$ is $l(\alpha) = \sum_u l_\alpha(u)$ over the internal nodes $u$ of $\mathcal G$.

**Segmental duplication count.** For $s \in V(S)$ let $G[\alpha, s]$ be the forest induced by the duplications mapped to $s$, ordered by the ancestor relation of $\mathcal G$. Duplications in one segmental event must be pairwise incomparable, and the minimum number of segmental events explaining them is the minimum number of antichains covering $G[\alpha,s]$. This equals its height $h_\alpha(s)$, the largest number of nodes on a chain of nodes of $G[\alpha,s]$ each an ancestor of the next. Define $\hat d(\alpha) = \sum_{s} h_\alpha(s)$ and, for costs $\delta$ (duplication) and $\lambda$ (loss),

$$\mathrm{cost}_{SD}(\mathcal G, S, \alpha) = \delta\, \hat d(\alpha) + \lambda\, l(\alpha).$$

The problem MPRST-SD asks for a reconciliation minimizing this cost.

**Theorem.** MPRST-SD is NP-hard for $\lambda = 0$ (any $\delta > 0$) and, by the same reduction, for $\lambda$ small enough compared with $\delta$, even when $\mathcal G$ is a single gene tree.

Its complexity for fixed costs with $\delta/\lambda$ close to $1$ (e.g. $\delta = 1 + \varepsilon$, $\lambda = 1$) is open.

## Depends on

- [Mirsky's theorem](../../../../../Combinatorics/partially-ordered-sets/mirsky-s-theorem/mirsky-dual.md)

## Proof depends on

- [Mirsky's theorem](../../../../../Combinatorics/partially-ordered-sets/mirsky-s-theorem/mirsky-dual.md)

## Expansion

Hardness for $\lambda = 0$ (and for $\lambda$ small compared with $\delta$) comes from a reduction in which grouping duplications into few antichains encodes a combinatorial covering problem; joining the trees of the forest under long speciation paths transfers it to a single tree.

## Sources

- R. Dondi, M. Lafond, C. Scornavacca, "Reconciling multiple genes trees via segmental duplications and losses", Algorithms for Molecular Biology 14:7 (2019), Theorems 2 and 3, <https://doi.org/10.1186/s13015-019-0139-6>, PMCID PMC6425616.
