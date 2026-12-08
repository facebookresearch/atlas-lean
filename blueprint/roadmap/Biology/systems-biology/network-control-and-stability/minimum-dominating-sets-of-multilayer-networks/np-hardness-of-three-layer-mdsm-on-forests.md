# NP-hardness of three-layer MDSM on forests

How hard is it to find a smallest set of nodes that dominates all layers of a three-layer network when no layer has a cycle? This page treats the computational complexity of that problem for layers that are forests.

**Definitions.** For a graph $G = (V,E)$, $U \subseteq V$ is a dominating set if every $v \in V$ is in $U$ or adjacent to a vertex of $U$; a minimum dominating set (MDS) has least cardinality. For a multiset $\mathcal G = \{G_i = (V_i, E_i) : i = 1,\dots,N\}$ of undirected graphs (layers) with $V = \bigcup_i V_i$, a set $U \subseteq V$ is a *dominating set for multilayer networks* (DSM) if

$$\forall i\ \forall v \in V_i:\quad v \in U \ \text{ or }\ \exists u \in U,\ \{u,v\} \in E_i .$$

A DSM of least cardinality is an MDSM. A three-layer network is one with $N = 3$.

**Theorem.** Computing an MDSM is NP-hard for three-layer networks even if no layer contains a cycle. (For a single forest an MDS is computable in polynomial time, so adding layers turns easy cases hard.)

## Depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)

## Proof depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)

## Expansion

The hardness proofs reduce from 3-SAT restricted to instances in which each variable occurs at most three times, at least once positively and once negatively, encoding the clauses in the layers, since each layer alone is easy.

## Sources

- J. C. Nacher, M. Ishitsuka, S. Miyazaki, T. Akutsu, "Finding and analysing the minimum set of driver nodes required to control multilayer networks", Scientific Reports 9 (2019), Theorem 4 (proof in the Supplementary Information), <https://doi.org/10.1038/s41598-018-37046-z>, PMCID PMC6345816.
