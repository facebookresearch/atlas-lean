# Isomorphism of tree-sibling time-consistent networks is GI-complete

**Definitions.** A rooted DAG (rDAG) has leaves (out-degree $0$), tree nodes (in-degree $\le 1$), hybrid nodes (in-degree $> 1$), and elementary nodes (tree nodes of out-degree $1$). For a finite label set $S$, an $S$-rDAG is an rDAG with leaves injectively labelled by $S$; isomorphisms must match equal labels. A **phylogenetic network on $S$** is an $S$-rDAG in which no tree node is elementary and every hybrid node has out-degree $1$ with a tree-node child. It is **tree-sibling** if every hybrid node has a sibling that is a tree node. A **temporal assignment** is a map $\tau : V \to \mathbb{N}$ with $\tau(u) = \tau(v)$ for every arc $(u,v)$ into a hybrid node and $\tau(u) < \tau(v)$ for every arc $(u,v)$ into a tree node; the network is **time-consistent** if one exists. Tree-sibling time-consistent networks are abbreviated TSTC.

A decision problem is **graph isomorphism-complete** (GI-complete) if it is polynomial-time equivalent to the isomorphism problem for finite graphs.

**Proposition 1 (cycle test for time consistency).** Let $E_H$ be the hybridization arcs of a phylogenetic network $N = (V, E)$ and $N^*$ the digraph on $V$ with arcs $E \cup \{(v,u) : (u,v) \in E_H\}$. Then $N$ is time-consistent iff $N^*$ has no cycle containing a tree arc of $N$.

**Proposition 2.** For every nonempty $S$, isomorphism of $S$-rDAGs is GI-complete.

**Theorem 3.** For every label set $S$ with $|S| \ge 3$, isomorphism of TSTC networks on $S$ is GI-complete.

**Proposition 4.** Up to relabelling, the only TSTC networks with fewer than three leaves are the one-node network and the tree with two leaves; so the bound $|S| \ge 3$ in Theorem 3 cannot be lowered.

**Corollary 5.** For $|S| \ge 3$, isomorphism of TSTC networks with leaves *bijectively* labelled by $S$ is GI-complete.

## Depends on

- [Isomorphism of tree-sibling time-consistent networks](isomorphism-dec.md)
- [Graph isomorphism](../../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/isomorphism-minors-and-subgraphs-with-a-property/simple-graph-iso-dec.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Expansion

The proof prerequisites for Proposition 2 and Theorem 3 are:

- GI-completeness of isomorphism of unlabelled rooted DAGs.
- Polynomial-time reductions in both directions between unlabelled rooted DAG isomorphism and $S$-rDAG isomorphism for every nonempty finite $S$.
- A polynomial-time reduction from $S$-rDAG isomorphism to TSTC network isomorphism on $S \cup \{a,b\}$ for every nonempty finite $S$ and distinct labels $a,b \notin S$.

## Sources

- G. Cardona, M. Llabrés, F. Rosselló, G. Valiente, "The comparison of tree-sibling time consistent phylogenetic networks is graph isomorphism-complete", The Scientific World Journal 2014 (2014) 254279, Propositions 1, 2, 4, Theorem 3 and Corollary 5, <https://doi.org/10.1155/2014/254279>, PMCID PMC3996867.
