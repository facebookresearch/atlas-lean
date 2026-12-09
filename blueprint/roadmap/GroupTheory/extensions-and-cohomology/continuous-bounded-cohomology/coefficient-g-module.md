# Coefficient G-module

This page defines the coefficient modules of a locally compact second countable group. These are Banach modules obtained by dualising separable continuous Banach modules, and they are the coefficients used in continuous bounded cohomology.

Let $G$ be a locally compact second countable (lcsc) Hausdorff topological group. A Banach $G$-module, as defined in [Banach G-module](banach-g-module.md), is a real Banach space $V$ equipped with a linear representation $\pi \colon G \to \mathrm{Isom}(V)$ by linear isometries. Such a module is continuous if the action map $G \times V \to V$ is jointly continuous. A Banach space is separable if it has a countable dense subset. For a Banach space $W$, $W'$ denotes its topological dual, the space of continuous linear functionals on $W$ with the dual norm. In the formula below, $\varphi \in V$ and $w \in V^\flat$, and $\pi$ also denotes the representation of $G$ on $V^\flat$.

**Definition.** A **coefficient $G$-module** is a Banach $G$-module $V$ equipped with an isometric identification $V = (V^\flat)'$ as the topological dual of a separable continuous Banach $G$-module $V^\flat$, where $G$ acts on $V$ by the contragredient isometric action $(\pi(g)\varphi)(w) = \varphi(\pi(g^{-1})w)$.

## Depends on

- [Banach G-module](banach-g-module.md)
- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)

## Proof depends on

None.

## Sources

- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Section 3.A.
- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626).
