# Selective false discovery rate

This page defines an error rate for hypotheses tested hierarchically down a rooted tree. It is a level-specific false discovery rate that weights the errors in each tested family by how that family was selected along its branch of the tree.

Let hypotheses be arranged in a rooted tree with levels $0, \dots, L$, each hypothesis having one parent, so that if a null hypothesis is true all its descendants are true. The level of a hypothesis is its distance from the root $H_0$. Children of the same parent $H_i$ at level $\ell - 1$ form the family $\mathcal{F}_i^{\ell}$. Testing is hierarchical: a family is tested only if its parent was rejected (the root is tested, or regarded as always rejected). For a rejected hypothesis $H_j$ let $\mathcal{S}_j$ be the set of rejected hypotheses in the family it indexes, and $A(i)$ the set of ancestors of $H_i$. Let $\mathcal{S}^{\ell-1}$ be the set of indices of the rejected hypotheses at level $\ell - 1$. Let $\mathrm{FDP}(\mathcal{F}_i^{\ell})$ be the false discovery proportion within $\mathcal{F}_i^{\ell}$: the number of rejected true nulls in the family divided by the number of rejected hypotheses in it, defined as $0$ if no hypothesis in the family is rejected. $\mathbb{E}$ denotes expectation over the data. The false discovery rate of the first level is the expected proportion of true nulls among the rejected level-1 hypotheses.

**Definition.** For a target level $\ell$, assign to each hypothesis rejected at level $\ell$ the error $\mathcal{E}_i(\ell) = 1$ if $H_i$ is a true null and $0$ otherwise, and recursively to each rejected hypothesis $H_j$ at a coarser level the average error of its rejected children, $\mathcal{E}_j(\ell) = \sum_{r \in \mathcal{S}_j}\mathcal{E}_r(\ell)/|\mathcal{S}_j|$ (with $0/0 = 0$), so that the root $H_0$ receives the error $\mathcal{E}_0(\ell)$. The selective false discovery rate at level $\ell$ is $\mathrm{sFDR}_\ell = \mathbb{E}\{\mathcal{E}_0(\ell)\}$. Equivalently $\mathcal{E}_0(\ell) = \sum_{i \in \mathcal{S}^{\ell-1}} w_i^{\ell}\,\mathrm{FDP}(\mathcal{F}_i^{\ell})$, a weighted average of the false discovery proportions of the selected level-$\ell$ families with random weights $w_i^{\ell} = 1/\prod_{j \in A(i)}|\mathcal{S}_j|$ for $\ell > 1$ and $w_0^1 = 1$. If the root is always rejected, $\mathrm{sFDR}_1$ is the ordinary false discovery rate of the first level.

## Depends on

None.

## Proof depends on

None.

## Expansion

The weight of a family's false discovery proportion is small when many rejections were made along the branch that selected it, and large when the branch was selected narrowly. Unlike the global false discovery rate at level $\ell$, $\mathrm{sFDR}_\ell$ cannot be kept small by many true discoveries in one rich family masking false discoveries scattered over many sparse families.

## Sources

- M. Bogomolov, C. B. Peterson, Y. Benjamini and C. Sabatti, "Hypotheses on a tree: new error rates and testing strategies", Biometrika 108 (2021), 575–590, <https://doi.org/10.1093/biomet/asaa086> (PMC9945647), section 3 ('Error rate'), Equation (2).
