# Lower bound for MDSM with many layers

When a multilayer network on one common node set has very many different layers, how close to all nodes must a set dominating every layer be? This page gives a lower bound on the minimum size of such a set in terms of the number of nodes and the minimum degree of the layers.

**Definitions.** For a multiset $\mathcal G = \{G_i = (V_i, E_i) : i = 1,\dots,N\}$ of undirected graphs (layers) with $V = \bigcup_i V_i$, a set $U \subseteq V$ is a *dominating set for multilayer networks* (DSM) if

$$\forall i\ \forall v \in V_i:\quad v \in U \ \text{ or }\ \exists u \in U,\ \{u,v\} \in E_i .$$

A DSM of least cardinality is an MDSM, of size $S_{\mathrm{MDSM}}(\mathcal G)$. Here $d_{\min}$ is the minimum degree of the layers, $n$ is the number of nodes, and $N(v)$ is the set of neighbours of a node $v$ in the layer considered.

**Proposition.** Let all layers share the node set $V$ with $|V| = n \ge d_{\min} + 1$, and suppose that for every node $v$ and every set $S$ of $d_{\min}$ other nodes some layer has $N(v) = S$. Then $S_{\mathrm{MDSM}}(\mathcal G) \ge n - d_{\min}$.

(The source states this for "sufficiently many" layers of minimum degree $d_{\min}$ and large $n$; its proof uses exactly the hypothesis above, and without it the bound can fail, since a set $V \setminus W$ with $|W| = d_{\min} + 1$ dominates most graphs of minimum degree $d_{\min}$.)

## Depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)

## Proof depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)

## Sources

- J. C. Nacher, M. Ishitsuka, S. Miyazaki, T. Akutsu, "Finding and analysing the minimum set of driver nodes required to control multilayer networks", Scientific Reports 9 (2019), Proposition 2 (proof in the Supplementary Information), <https://doi.org/10.1038/s41598-018-37046-z>, PMCID PMC6345816.
