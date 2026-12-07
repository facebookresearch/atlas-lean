# Reachable leaf labels equal the clade union

This page concerns history subpartition DAGs (history sDAGs), which encode ensembles of internally labelled trees. It asks which leaf labels can be reached by following edges down from a given node, and how they compare with the clade union that the node stores.

**Definitions.** Fix a finite label set $Y$ (for example all nucleotide sequences of a fixed length). Let $\mathrm{Part}(Y)$ be the family consisting of $\emptyset$ and of every collection $U$ of at least two pairwise disjoint nonempty subsets (clades) of $Y$. A **node-clade pair** is a node $(\ell, U)$ together with a clade $C \in U$. A **history sDAG** on $Y$ is a directed graph $(V, E)$ with
- $V \subseteq (Y \times \mathrm{Part}(Y)) \cup \{\rho\}$, where $\rho$ is a universal ancestor node; for $v = (\ell, U) \ne \rho$ its **clade union** is $\mathrm{CU}(v) = \{\ell\}$ if $U = \emptyset$ and $\bigcup_{C \in U} C$ otherwise;
- every node reachable from $\rho$, and $\rho$ with no incoming edge;
- for every edge $((\ell_1, U_1), v_2)$ with parent $\ne \rho$, $\mathrm{CU}(v_2) \in U_1$ (the edge descends from the node-clade pair $((\ell_1,U_1), \mathrm{CU}(v_2))$);
- for every node $v = (\ell, U)$ and every $C \in U$, at least one edge descending from $(v, C)$.

A node of the form $(\ell, \emptyset)$ is a **leaf node**, and its label $\ell$ is a **leaf label**. A node $w$ is **reachable** from a node $v$ when a directed path, possibly of length zero, leads from $v$ to $w$.

**Lemma.** Let $v \ne \rho$ be a node of a history sDAG on the finite label set $Y$. In a history sDAG the leaf labels reachable from $v$ are exactly $\mathrm{CU}(v)$.

## Sources

- W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III, F. A. Matsen IV, "Representing and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph", Journal of Mathematical Biology 87 (2023) 75, one of Lemmas 3-5 (proof in Appendix A), <https://doi.org/10.1007/s00285-023-02006-3>, PMCID PMC10600060.
