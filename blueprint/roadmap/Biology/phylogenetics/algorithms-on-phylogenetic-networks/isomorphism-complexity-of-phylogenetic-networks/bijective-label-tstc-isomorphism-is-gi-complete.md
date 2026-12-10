# Bijective-label TSTC isomorphism is GI-complete

This page concerns the isomorphism problem for tree-sibling time-consistent phylogenetic networks under the common convention that every label in the taxon set is carried by exactly one leaf, instead of by at most one.

**Definitions.** A rooted DAG (rDAG) has leaves (out-degree $0$), tree nodes (in-degree $\le 1$), hybrid nodes (in-degree $> 1$), and elementary nodes (tree nodes of out-degree $1$). Two nodes are siblings if they share a parent. For a finite label set $S$, an $S$-rDAG is an rDAG with leaves injectively labelled by $S$; isomorphisms must match equal labels. Its leaves are **bijectively** labelled by $S$ when, in addition, every label in $S$ is carried by some leaf. A **phylogenetic network on $S$** is an $S$-rDAG in which no tree node is elementary and every hybrid node has out-degree $1$ with a tree-node child. It is **tree-sibling** if every hybrid node has a sibling that is a tree node. A **temporal assignment** is a map $\tau : V \to \mathbb{N}$ with $\tau(u) = \tau(v)$ for every arc $(u,v)$ into a hybrid node and $\tau(u) < \tau(v)$ for every arc $(u,v)$ into a tree node; the network is **time-consistent** if one exists. Tree-sibling time-consistent networks are abbreviated TSTC.

A decision problem is **graph isomorphism-complete** (GI-complete) if it is polynomial-time equivalent to the isomorphism problem for finite graphs.

**Theorem.** For $|S| \ge 3$, isomorphism of TSTC networks with leaves *bijectively* labelled by $S$ is GI-complete.

## Sources

- G. Cardona, M. Llabrés, F. Rosselló, G. Valiente, "The comparison of tree-sibling time consistent phylogenetic networks is graph isomorphism-complete", The Scientific World Journal 2014 (2014) 254279, Corollary 5 (Section 3), <https://doi.org/10.1155/2014/254279>, PMCID PMC3996867.
