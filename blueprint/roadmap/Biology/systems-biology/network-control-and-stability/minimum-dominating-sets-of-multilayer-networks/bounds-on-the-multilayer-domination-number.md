# Bounds on the multilayer domination number

How large must a set of nodes be that dominates every layer of a multilayer network at once? This page compares the size of a minimum dominating set for multilayer networks with the domination numbers of the single layers, and says when each comparison is tight.

**Definitions.** For a graph $G = (V,E)$, $U \subseteq V$ is a dominating set if every $v \in V$ is in $U$ or adjacent to a vertex of $U$; a minimum dominating set (MDS) has least cardinality, the domination number $S_{\mathrm{MDS}}(G)$ of $G$. For a multiset $\mathcal G = \{G_i = (V_i, E_i) : i = 1,\dots,N\}$ of undirected graphs (layers) with $V = \bigcup_i V_i$, a set $U \subseteq V$ is a *dominating set for multilayer networks* (DSM) if

$$\forall i\ \forall v \in V_i:\quad v \in U \ \text{ or }\ \exists u \in U,\ \{u,v\} \in E_i .$$

A DSM of least cardinality is an MDSM, of size $S_{\mathrm{MDSM}}(\mathcal G)$. Choosing an MDSM as driver nodes, each able to control its links independently, makes every layer structurally controllable in the dominating-set framework.

**Proposition.** For a multilayer network $\mathcal G = \{G_1,\dots,G_N\}$ as above,

$$\max_{i} S_{\mathrm{MDS}}(G_i) \ \le\ S_{\mathrm{MDSM}}(\mathcal G)\ \le\ \sum_{i=1}^N S_{\mathrm{MDS}}(G_i).$$

Both are attained: the lower bound when all layers are identical, the upper bound when the $V_i$ are pairwise disjoint.

## Depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)
- [Domination number](../../../../GraphTheory/independence-and-domination/dominating-sets/domination-number.md)

## Proof depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)
- [Domination number](../../../../GraphTheory/independence-and-domination/dominating-sets/domination-number.md)

## Expansion

An MDSM dominates each layer, so it is at least as large as each single-layer MDS; conversely, the union of one MDS per layer dominates every layer. If the layers are equal the two notions coincide, and if their node sets are disjoint no node can serve two layers. For $k$-regular random layers a recursive probabilistic (mean-field type) estimate, generalizing the single-graph analysis, predicts MDSM sizes far below the sum bound, and on 70 genome-scale metabolic networks the MDSM of several species is not much larger than a single-species MDS.

## Sources

- J. C. Nacher, M. Ishitsuka, S. Miyazaki, T. Akutsu, "Finding and analysing the minimum set of driver nodes required to control multilayer networks", Scientific Reports 9 (2019), Proposition 1, <https://doi.org/10.1038/s41598-018-37046-z>, PMCID PMC6345816.
