# Isomorphism of TSTC networks is GI-complete

This page concerns the complexity of deciding whether two tree-sibling time-consistent phylogenetic networks on a given label set are isomorphic. The problem is compared with the isomorphism problem for finite graphs.

**Definitions.** A rooted DAG (rDAG) has leaves (out-degree $0$), tree nodes (in-degree $\le 1$), hybrid nodes (in-degree $> 1$), and elementary nodes (tree nodes of out-degree $1$). Two nodes are siblings if they share a parent. An arc $(u,v)$ is a tree arc when $v$ is a tree node, and a hybridization arc when $v$ is a hybrid node. For a finite label set $S$, an $S$-rDAG is an rDAG with leaves injectively labelled by $S$; isomorphisms must match equal labels. A **phylogenetic network on $S$** is an $S$-rDAG in which no tree node is elementary and every hybrid node has out-degree $1$ with a tree-node child. It is **tree-sibling** if every hybrid node has a sibling that is a tree node. A **temporal assignment** is a map $\tau : V \to \mathbb{N}$ with $\tau(u) = \tau(v)$ for every arc $(u,v)$ into a hybrid node and $\tau(u) < \tau(v)$ for every arc $(u,v)$ into a tree node; the network is **time-consistent** if one exists. Tree-sibling time-consistent networks are abbreviated TSTC.

A decision problem is **graph isomorphism-complete** (GI-complete) if it is polynomial-time equivalent to the isomorphism problem for finite graphs.

**Theorem.** For every label set $S$ with $|S| \ge 3$, isomorphism of TSTC networks on $S$ is GI-complete.

## Expansion

The proof reduces $S$-rDAG isomorphism, which is GI-complete by [Isomorphism of S-rDAGs is GI-complete](isomorphism-of-s-rdags-is-gi-complete.md), with $S = \{1,\dots,n\}$, to TSTC isomorphism on $S \cup \{n+1, n+2\}$ (TSTC networks are a special case of $S$-rDAGs, giving the other direction). Starting from an $S$-rDAG $N$ that is not already a tree, (1) give every hybrid node a single new tree child that takes over its children; (2) subdivide every hybridization arc by a new node; (3) give every elementary node a new tree child $v'$; (4) subdivide the arc into the largest occurring label $m$ by a node $w_m$; (5) add two new nodes $a, b$ with arcs from every $v'$ and from $w_m$, so $a, b$ are hybrid; (6) hang new leaves $n+1$ under $a$ and $n+2$ under $b$. The result $\bar N$ has no elementary nodes, every hybrid node now has a tree sibling (the child $v'$ of the subdivision node on any incoming arc, or $w_m$'s leaf $m$ for $a$ and $b$), and [Cycle test for time consistency](cycle-test-for-time-consistency.md) shows time consistency. The construction is invertible in polynomial time, so $N_1 \cong N_2$ iff $\bar N_1 \cong \bar N_2$.

Consequence: semibinary TSTC networks (all hybrid in-degrees $2$) admit polynomial-time metrics separating non-isomorphic networks, for example the $\mu$-distance, but a polynomial-time metric with the separation property on *all* TSTC networks would place graph isomorphism in P.

## Sources

- G. Cardona, M. Llabrés, F. Rosselló, G. Valiente, "The comparison of tree-sibling time consistent phylogenetic networks is graph isomorphism-complete", The Scientific World Journal 2014 (2014) 254279, Theorem 3 (Section 3), <https://doi.org/10.1155/2014/254279>, PMCID PMC3996867.
