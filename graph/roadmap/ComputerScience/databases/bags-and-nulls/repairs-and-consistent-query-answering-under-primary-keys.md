# Repairs and consistent query answering under primary keys

This node collects consistent query answering under primary keys and the attack-graph
classification for self-join-free Boolean conjunctive queries.

## Expansion

1. **Repairs.** Give the foundational definitions for finite instances with one primary key per relation. A block groups all facts of a relation with the same key values. A repair is an inclusion-maximal subset with no two distinct facts in the same block. The existing block-selection characterization, that a repair contains exactly one fact per block, is downstream of these definitions.
2. **CERTAINTY.** Give a separate definition of the decision problem that accepts a finite input instance precisely when a fixed Boolean query $q$ is true in every repair. The query and the schema, including its keys, are fixed rather than supplied as input.
3. **Classification.** Establish the three cases of Theorem 2 for a fixed self-join-free Boolean conjunctive query. An acyclic attack graph gives first-order definability. A cyclic graph with no strong cycle gives polynomial-time decidability and deterministic logspace hardness under first-order many-one reductions. A strong cycle gives coNP-completeness. Grounding preserves acyclicity; the uniform choice of key values for an unattacked atom and the first-order rewriting still need supporting pages. The cyclic logspace lower bound, the polynomial-time upper bound without strong cycles, and the coNP-hardness and membership bounds also need supporting pages.
4. **Statement prerequisite.** Conjunctive queries, their answers, and canonical databases.

## Depends on


- [Functional dependency](../functional-dependencies/fd.md)
- [Attack graph of a self-join-free Boolean conjunctive query](conjunctive-query-attack-graph.md)

## Proof depends on

- [Grounding a variable preserves attack-graph acyclicity](acyclic-attacks-after-grounding.md)

## Sources

- A Trichotomy in the Data Complexity of Certain Query Answering for Conjunctive Queries (Koutris, Wijsen), arXiv:1501.07864v1 — full version of the PODS 2015 paper, Section 3 (blocks and repairs, p. 3; CERTAINTY(q), p. 4), Section 4 (the sets $F^{+,q}$, attacks with witnesses, weak and strong attacks and cycles, p. 5) and Theorem 2 (the trichotomy, p. 6). <https://arxiv.org/pdf/1501.07864v1>
- A Dichotomy on the Complexity of Consistent Query Answering for Atoms with Simple Keys (Koutris, Suciu), arXiv:1212.6636 — arXiv (ICDT 2014). <https://arxiv.org/pdf/1212.6636> Background reference.
