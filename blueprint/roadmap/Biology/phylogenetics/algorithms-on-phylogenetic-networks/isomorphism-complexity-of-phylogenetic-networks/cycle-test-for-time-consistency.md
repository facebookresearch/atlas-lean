# Cycle test for time consistency

This page gives a graph test for when a phylogenetic network admits a temporal assignment. The test uses a digraph that is built from the network by adding a reversed copy of every hybridization arc.

**Definitions.** A rooted DAG (rDAG) has leaves (out-degree $0$), tree nodes (in-degree $\le 1$), hybrid nodes (in-degree $> 1$), and elementary nodes (tree nodes of out-degree $1$). An arc $(u,v)$ is a **tree arc** when $v$ is a tree node, and a **hybridization arc** when $v$ is a hybrid node. For a finite label set $S$, an $S$-rDAG is an rDAG with leaves injectively labelled by $S$. A **phylogenetic network on $S$** is an $S$-rDAG in which no tree node is elementary and every hybrid node has out-degree $1$ with a tree-node child. A **temporal assignment** is a map $\tau : V \to \mathbb{N}$ with $\tau(u) = \tau(v)$ for every arc $(u,v)$ into a hybrid node and $\tau(u) < \tau(v)$ for every arc $(u,v)$ into a tree node; the network is **time-consistent** if one exists.

**Proposition.** Let $E_H$ be the hybridization arcs of a phylogenetic network $N = (V, E)$ and $N^*$ the digraph on $V$ with arcs $E \cup \{(v,u) : (u,v) \in E_H\}$. Then $N$ is time-consistent iff $N^*$ has no cycle containing a tree arc of $N$.

## Sources

- G. Cardona, M. Llabrés, F. Rosselló, G. Valiente, "The comparison of tree-sibling time consistent phylogenetic networks is graph isomorphism-complete", The Scientific World Journal 2014 (2014) 254279, Proposition 1 (Section 2), <https://doi.org/10.1155/2014/254279>, PMCID PMC3996867.
