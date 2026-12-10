# Isomorphism of S-rDAGs is GI-complete

This page concerns the complexity of deciding whether two rooted DAGs are isomorphic when their leaves carry distinct labels from a fixed finite set. The problem is compared with the isomorphism problem for finite graphs.

**Definitions.** A rooted DAG (rDAG) has leaves (out-degree $0$), tree nodes (in-degree $\le 1$) and hybrid nodes (in-degree $> 1$). For a finite label set $S$, an $S$-rDAG is an rDAG with leaves injectively labelled by $S$; isomorphisms must match equal labels.

A decision problem is **graph isomorphism-complete** (GI-complete) if it is polynomial-time equivalent to the isomorphism problem for finite graphs.

**Proposition.** For every nonempty $S$, isomorphism of $S$-rDAGs is GI-complete.

## Expansion

An injectively labelled rDAG reduces to an unlabelled one by replacing label $k$ with $k$ fresh leaf children; conversely an unlabelled rDAG becomes an $S$-rDAG by adding one new leaf labelled $1$ below every old leaf. Both blow-ups are polynomial and isomorphism-preserving, and rDAG isomorphism is itself GI-complete.

## Sources

- G. Cardona, M. Llabrés, F. Rosselló, G. Valiente, "The comparison of tree-sibling time consistent phylogenetic networks is graph isomorphism-complete", The Scientific World Journal 2014 (2014) 254279, Proposition 2 (Section 3), <https://doi.org/10.1155/2014/254279>, PMCID PMC3996867.
