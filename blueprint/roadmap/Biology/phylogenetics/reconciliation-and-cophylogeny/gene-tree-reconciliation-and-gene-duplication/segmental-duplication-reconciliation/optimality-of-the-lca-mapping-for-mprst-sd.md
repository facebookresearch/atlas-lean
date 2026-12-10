# Optimality of the LCA mapping for MPRST-SD

This page is about reconciling a forest of gene trees with a species tree, where duplications in one species node can be grouped into segmental events, at a cost $\delta$ per segmental duplication and $\lambda$ per loss. It asks when mapping every gene node as low as possible already gives a reconciliation of minimum cost.

**Setting.** Let $S$ be a rooted binary species tree and $\mathcal G$ a forest of rooted binary gene trees whose leaves are labelled by species. For nodes $x, y$ of $S$, write $y \le x$ when $y$ is $x$ or a descendant of $x$. Two nodes are incomparable when neither is below the other, and $\mathrm{LCA}_S(x, y)$ is their lowest common ancestor in $S$. A reconciliation $\alpha$ maps every gene node $u$ to a species node $\alpha_r(u)$ and an event $\alpha_e(u) \in \{S, D, C\}$ (speciation, duplication, contemporary leaf) such that leaves map to their species, a speciation $u$ with children $u_1, u_2$ has $\alpha_r(u) = \mathrm{LCA}_S(\alpha_r(u_1), \alpha_r(u_2))$ with $\alpha_r(u_1), \alpha_r(u_2)$ incomparable, and a duplication satisfies $\alpha_r(u) \ge \alpha_r(u_1), \alpha_r(u_2)$ (evolution cannot go back in time). The LCA mapping $\mu$ is the reconciliation mapping each node as low as possible: $\mu_r(u) = \mathrm{LCA}_S(\mu_r(u_1), \mu_r(u_2))$ for every internal node $u$ with children $u_1, u_2$, and $\mu_e(u) = S$ whenever this is allowed. For $y \le x$ in $S$ let $\mathrm{dist}(x,y)$ be the number of arcs on the path from $x$ to $y$. The number of losses at an internal node $u$ with children $u_1, u_2$ is

$$l_\alpha(u) = \mathrm{dist}(\alpha_r(u), \alpha_r(u_1)) + \mathrm{dist}(\alpha_r(u), \alpha_r(u_2)) - 2\,[\alpha_e(u) = S],$$

that is, the two distances minus $2$ at a speciation and their plain sum at a duplication, and the number of losses of $\alpha$ is $l(\alpha) = \sum_u l_\alpha(u)$ over the internal nodes $u$ of $\mathcal G$. The event label matters: a node labelled $D$ is charged the plain sum even when its children's images are incomparable.

**Segmental duplication count.** For $s \in V(S)$ let $G[\alpha, s]$ be the forest induced by the duplications mapped to $s$, ordered by the ancestor relation of $\mathcal G$. Duplications in one segmental event must be pairwise incomparable, and the minimum number of segmental events explaining them is the minimum number of antichains covering $G[\alpha,s]$. This equals its height $h_\alpha(s)$, the largest number of nodes on a chain of nodes of $G[\alpha,s]$ each an ancestor of the next. Define $\hat d(\alpha) = \sum_{s} h_\alpha(s)$ and, for costs $\delta$ (duplication) and $\lambda$ (loss),

$$\mathrm{cost}_{SD}(\mathcal G, S, \alpha) = \delta\, \hat d(\alpha) + \lambda\, l(\alpha).$$

The problem MPRST-SD asks for a reconciliation minimizing this cost.

**Theorem.** If $\lambda \ge \delta$, the LCA mapping $\mu$ is an optimal reconciliation; if $\lambda > \delta$ it is the unique optimum.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)
- [Mirsky's theorem](../../../../../Combinatorics/partially-ordered-sets/mirsky-s-theorem/mirsky-dual.md)

## Proof depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Expansion

Changing a feasible duplication into a speciation never increases cost, so optimal reconciliations take speciations wherever allowed. When losses are at least as expensive as duplications, pushing anything above its LCA image only adds losses, which gives the theorem.

## Sources

- R. Dondi, M. Lafond, C. Scornavacca, "Reconciling multiple genes trees via segmental duplications and losses", Algorithms for Molecular Biology 14:7 (2019), Theorem 1, <https://doi.org/10.1186/s13015-019-0139-6>, PMCID PMC6425616.
