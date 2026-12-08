# The TreeBH procedure

This page defines a hierarchical testing procedure for hypotheses arranged in a rooted tree. The procedure tests the tree level by level from the root. It applies the Benjamini–Hochberg procedure to each selected family, at a working level set by the rejections made along that family's branch.

Let hypotheses be arranged in a rooted tree with levels $0, \dots, L$, each hypothesis having one parent, so that if a null hypothesis is true all its descendants are true. Each hypothesis has a valid $p$-value. Children of the same parent $H_i$ at level $\ell - 1$ form the family $\mathcal{F}_i^{\ell}$, so $\mathcal{F}_0^{1}$ is the family of level-1 hypotheses, the children of the root $H_0$. Testing is hierarchical: a family is tested only if its parent was rejected (the root is tested at level $q^{(0)}$, or regarded as always rejected). For a rejected hypothesis $H_j$ let $\mathcal{S}_j$ be the set of rejected hypotheses in the family it indexes, and $A(i)$ the set of ancestors of $H_i$. The targets $q^{(1)}, \dots, q^{(L)}$ are the prespecified bounds in $[0, 1]$ for the levels $1, \dots, L$.

**Definition.** The TreeBH procedure runs as follows. Given targets $q^{(1)}, \dots, q^{(L)}$: (1) apply the [Benjamini–Hochberg procedure](../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/bh-rejections.md) at level $q^{(1)}$ to the family $\mathcal{F}_0^{1}$; stop if nothing is rejected. (2) For $\ell = 2, \dots, L$: for every family $\mathcal{F}_i^{\ell}$ whose parent $H_i$ was rejected, apply the Benjamini–Hochberg procedure with working level $q_i = \{\prod_{j \in A(i)}|\mathcal{S}_j|/|\mathcal{F}_j|\}\,q^{(\ell)}$, where $\mathcal{F}_j$ is the family containing the children of $H_j$; stop when no rejections are made or $\ell = L$.

Parent $p$-values are typically obtained by Simes' rule from their children, $p_i = \min_j p_{(j)}\,k/j$ over the $k$ sorted $p$-values of the family. Here $p_{(1)} \le \dots \le p_{(k)}$ are the $p$-values of the $k$ hypotheses in the family indexed by $H_i$, sorted in increasing order.

## Depends on

- [Benjamini–Hochberg rejection set](../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/bh-rejections.md)
- [Selective false discovery rate](selective-false-discovery-rate.md)

## Proof depends on

None.

## Expansion

The working levels $q_i$ of TreeBH mirror exactly the weights $w_i^{\ell} = 1/\prod_{j \in A(i)}|\mathcal{S}_j|$ of the selective false discovery rate. So they extend the Benjamini–Bogomolov adjustment for two levels to arbitrarily many.

## Sources

- M. Bogomolov, C. B. Peterson, Y. Benjamini and C. Sabatti, "Hypotheses on a tree: new error rates and testing strategies", Biometrika 108 (2021), 575–590, <https://doi.org/10.1093/biomet/asaa086> (PMC9945647), section 4.1 ('The TreeBH procedure'), Steps 1–ℓ.
