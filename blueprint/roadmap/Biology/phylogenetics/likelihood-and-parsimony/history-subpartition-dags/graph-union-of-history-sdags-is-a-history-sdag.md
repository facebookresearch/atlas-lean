# Graph union of history sDAGs is a history sDAG

This page concerns how history sDAGs are built from collections of histories by taking the union of their nodes and edges. It asks whether this union is again a history sDAG, and how the histories used to build it relate to the histories that the result contains.

**Definitions.** Fix a label set $Y$ (for example all nucleotide sequences of a fixed length). Let $\mathrm{Part}(Y)$ be the family consisting of $\emptyset$ and of every collection $U$ of at least two pairwise disjoint nonempty subsets (clades) of $Y$. A **node-clade pair** is a node $(\ell, U)$ together with a clade $C \in U$. A **history sDAG** on $Y$ is a directed graph $(V, E)$ with
- $V \subseteq (Y \times \mathrm{Part}(Y)) \cup \{\rho\}$, where $\rho \in V$ is a universal ancestor node; for $v = (\ell, U) \ne \rho$ its **clade union** is $\mathrm{CU}(v) = \{\ell\}$ if $U = \emptyset$ and $\bigcup_{C \in U} C$ otherwise;
- every node reachable from $\rho$, and $\rho$ with no incoming edge;
- for every edge $((\ell_1, U_1), v_2)$ with parent $\ne \rho$, $\mathrm{CU}(v_2) \in U_1$ (the edge descends from the node-clade pair $((\ell_1,U_1), \mathrm{CU}(v_2))$);
- for every node $v = (\ell, U)$ and every $C \in U$, at least one edge descending from $(v, C)$.

A **history** is a history sDAG in which $\rho$ has exactly one child and every node-clade pair has exactly one descending edge. For a history $t$, write $V_t$ and $E_t$ for its node set and edge set. The **graph union** of two history sDAGs $(V, E)$ and $(V', E')$ is $(V \cup V', E \cup E')$. A **trim** of a history sDAG $(V, E)$ is a history sDAG $(V', E')$ on $Y$ with $V' \subseteq V$ and $E' \subseteq E$. A history $t$ is **contained** in $(V, E)$ when $(V_t, E_t)$ is a trim of $(V, E)$. For a collection $T$ of histories on $Y$, the unions below run over $t \in T$, and $D(T)$ is the set of histories contained in $\big(\bigcup_{t} V_t, \bigcup_t E_t\big)$.

**Lemma.** The graph union of two history sDAGs on $Y$ is a history sDAG; hence a nonempty collection $T$ of histories on $Y$ determines the history sDAG $\big(\bigcup_{t} V_t, \bigcup_t E_t\big)$, whose set of contained histories $D(T)$ satisfies $T \subseteq D(T)$.

## Expansion

Storing subpartitions on nodes is what makes the union operation faithful: two tree nodes with the same label but different child clades stay distinct. The union usually contains strictly more histories than were used to build it, obtained by swapping subhistories below nodes that share label and subpartition, which is how the structure compactly represents large ensembles of maximum-parsimony trees, for example of SARS-CoV-2 or B-cell lineage sequences.

## Sources

- W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III, F. A. Matsen IV, "Representing and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph", Journal of Mathematical Biology 87 (2023) 75, Lemma 6, with Definitions 6-7, <https://doi.org/10.1007/s00285-023-02006-3>, PMCID PMC10600060.
