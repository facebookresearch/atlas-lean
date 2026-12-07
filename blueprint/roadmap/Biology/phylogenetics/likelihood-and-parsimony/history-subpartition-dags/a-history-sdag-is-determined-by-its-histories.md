# A history sDAG is determined by its histories

This page concerns how a history sDAG relates to the histories it contains. It asks whether rebuilding a history sDAG from those histories, by taking the graph union of their nodes and edges, gives back the history sDAG it started from.

**Definitions.** Fix a label set $Y$ (for example all nucleotide sequences of a fixed length). Let $\mathrm{Part}(Y)$ be the family consisting of $\emptyset$ and of every collection $U$ of at least two pairwise disjoint nonempty subsets (clades) of $Y$. A **node-clade pair** is a node $(\ell, U)$ together with a clade $C \in U$. A **history sDAG** on $Y$ is a directed graph $(V, E)$ with
- $V \subseteq (Y \times \mathrm{Part}(Y)) \cup \{\rho\}$, where $\rho \in V$ is a universal ancestor node; for $v = (\ell, U) \ne \rho$ its **clade union** is $\mathrm{CU}(v) = \{\ell\}$ if $U = \emptyset$ and $\bigcup_{C \in U} C$ otherwise;
- every node reachable from $\rho$, and $\rho$ with no incoming edge;
- for every edge $((\ell_1, U_1), v_2)$ with parent $\ne \rho$, $\mathrm{CU}(v_2) \in U_1$ (the edge descends from the node-clade pair $((\ell_1,U_1), \mathrm{CU}(v_2))$);
- for every node $v = (\ell, U)$ and every $C \in U$, at least one edge descending from $(v, C)$.

A **history** is a history sDAG in which $\rho$ has exactly one child and every node-clade pair has exactly one descending edge. For a history $t$, write $V_t$ and $E_t$ for its node set and edge set. A **trim** of a history sDAG $(V, E)$ is a history sDAG $(V', E')$ on $Y$ with $V' \subseteq V$ and $E' \subseteq E$. A history $t$ is **contained** in $(V, E)$ when $(V_t, E_t)$ is a trim of $(V, E)$. The **history sDAG constructed from** a set $T$ of histories on $Y$ is the graph union $\big(\bigcup_{t \in T} V_t, \bigcup_{t \in T} E_t\big)$.

**Lemma.** A history sDAG is the history sDAG constructed from the set of histories it contains, provided that its universal ancestor node $\rho$ has at least one child.

## Sources

- W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III, F. A. Matsen IV, "Representing and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph", Journal of Mathematical Biology 87 (2023) 75, Lemmas 7-8 (after Definition 7), <https://doi.org/10.1007/s00285-023-02006-3>, PMCID PMC10600060.
