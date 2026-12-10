# A history sDAG is a history iff it is a tree

This page concerns history sDAGs and the histories among them, which are the history sDAGs that encode a single internally labelled tree. It asks how the histories can be recognised among all history sDAGs from the shape of the underlying directed graph.

**Definitions.** Fix a label set $Y$ (for example all nucleotide sequences of a fixed length). Let $\mathrm{Part}(Y)$ be the family consisting of $\emptyset$ and of every collection $U$ of at least two pairwise disjoint nonempty subsets (clades) of $Y$. A **node-clade pair** is a node $(\ell, U)$ together with a clade $C \in U$. A **history sDAG** on $Y$ is a directed graph $(V, E)$ with
- $V \subseteq (Y \times \mathrm{Part}(Y)) \cup \{\rho\}$, where $\rho$ is a universal ancestor node; for $v = (\ell, U) \ne \rho$ its **clade union** is $\mathrm{CU}(v) = \{\ell\}$ if $U = \emptyset$ and $\bigcup_{C \in U} C$ otherwise;
- every node reachable from $\rho$, and $\rho$ with no incoming edge;
- for every edge $((\ell_1, U_1), v_2)$ with parent $\ne \rho$, $\mathrm{CU}(v_2) \in U_1$ (the edge descends from the node-clade pair $((\ell_1,U_1), \mathrm{CU}(v_2))$);
- for every node $v = (\ell, U)$ and every $C \in U$, at least one edge descending from $(v, C)$.

A **history** is a history sDAG in which $\rho$ has exactly one child and every node-clade pair has exactly one descending edge. A history sDAG is a **tree** when no two of its edges have the same child node, so that every node other than $\rho$ has exactly one incoming edge.

**Lemma.** A history sDAG is a history if and only if it is a tree with exactly one edge leaving $\rho$.

## Expansion

Choosing one descending edge for every node-clade pair, starting from one child of $\rho$, carves out a tree, which is a history; conversely a history has one child per clade and cannot contain two paths to one node because sibling clades are disjoint.

## Sources

- W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III, F. A. Matsen IV, "Representing and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph", Journal of Mathematical Biology 87 (2023) 75, Appendix A, lemma that a history sDAG is a history exactly when it is a tree with one edge leaving the UA node (one of Lemmas 3-5), <https://doi.org/10.1007/s00285-023-02006-3>, PMCID PMC10600060.
