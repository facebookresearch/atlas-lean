# TSTC networks with fewer than three leaves

This page asks which tree-sibling time-consistent phylogenetic networks have at most two leaves. The answer bears on whether the lower bound on the size of the label set in the GI-completeness of TSTC isomorphism can be weakened.

**Definitions.** A rooted DAG (rDAG) has leaves (out-degree $0$), tree nodes (in-degree $\le 1$), hybrid nodes (in-degree $> 1$), and elementary nodes (tree nodes of out-degree $1$). Two nodes are siblings if they share a parent. For a finite label set $S$, an $S$-rDAG is an rDAG with leaves injectively labelled by $S$. A **phylogenetic network on $S$** is an $S$-rDAG in which no tree node is elementary and every hybrid node has out-degree $1$ with a tree-node child. A phylogenetic tree is a phylogenetic network without hybrid nodes. The network is **tree-sibling** if every hybrid node has a sibling that is a tree node. A **temporal assignment** is a map $\tau : V \to \mathbb{N}$ with $\tau(u) = \tau(v)$ for every arc $(u,v)$ into a hybrid node and $\tau(u) < \tau(v)$ for every arc $(u,v)$ into a tree node; the network is **time-consistent** if one exists. Tree-sibling time-consistent networks are abbreviated TSTC. The one-node network consists of a single node, which is a labelled leaf. The tree with two leaves is the phylogenetic tree whose root has exactly two children, both leaves (Newick code `(1,2);`).

**Proposition.** Up to relabelling, the only TSTC networks with fewer than three leaves are the one-node network and the tree with two leaves; so the bound $|S| \ge 3$ in [Isomorphism of TSTC networks is GI-complete](isomorphism-of-tstc-networks-is-gi-complete.md) cannot be lowered.

## Sources

- G. Cardona, M. Llabrés, F. Rosselló, G. Valiente, "The comparison of tree-sibling time consistent phylogenetic networks is graph isomorphism-complete", The Scientific World Journal 2014 (2014) 254279, Proposition 4 and the remark before it (Section 3), <https://doi.org/10.1155/2014/254279>, PMCID PMC3996867.
