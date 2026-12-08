# NP-hardness of two-layer MDSM with cycle layers

How hard is it to find a smallest set of nodes that dominates both layers of a two-layer network when each layer has a very simple shape? This page treats the computational complexity of that problem for layers made of cycles and at most one star.

**Definitions.** For a graph $G = (V,E)$, $U \subseteq V$ is a dominating set if every $v \in V$ is in $U$ or adjacent to a vertex of $U$. For a multiset $\mathcal G = \{G_i = (V_i, E_i) : i = 1,\dots,N\}$ of undirected graphs (layers) with $V = \bigcup_i V_i$, a set $U \subseteq V$ is a *dominating set for multilayer networks* (DSM) if

$$\forall i\ \forall v \in V_i:\quad v \in U \ \text{ or }\ \exists u \in U,\ \{u,v\} \in E_i .$$

A DSM of least cardinality is an MDSM. A two-layer network is one with $N = 2$. A star is a tree in which one centre node is adjacent to all other nodes.

**Theorem.** Computing an MDSM is NP-hard for two-layer networks even if each layer consists of cycles and at most one star.

## Depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)

## Proof depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)

## Expansion

The hardness proofs reduce from 3-SAT restricted to instances in which each variable occurs at most three times, at least once positively and once negatively, encoding the clauses in the layers, since each layer alone is easy.

## Sources

- J. C. Nacher, M. Ishitsuka, S. Miyazaki, T. Akutsu, "Finding and analysing the minimum set of driver nodes required to control multilayer networks", Scientific Reports 9 (2019), Theorem 3 (proof in the Supplementary Information), <https://doi.org/10.1038/s41598-018-37046-z>, PMCID PMC6345816.
