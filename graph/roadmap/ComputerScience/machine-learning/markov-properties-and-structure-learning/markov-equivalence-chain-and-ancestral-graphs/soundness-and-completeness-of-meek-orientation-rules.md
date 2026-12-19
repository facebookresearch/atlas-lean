# Soundness and completeness of Meek's orientation rules

From the pattern of a DAG, Meek's rules R1–R3 orient exactly the edges shared by all Markov-equivalent DAGs; with background knowledge of required orientations, rules R1–R4 do the same for the DAGs compatible with that knowledge.

**Theorem (Meek's orientation rules).** For a partially directed graph write $a\to b$ for a directed edge and $a-b$ for an undirected one; $a\cdots b$ means $a$ and $b$ are adjacent by an edge of either kind. The rules orient an undirected edge as follows, all other listed pairs being nonadjacent where stated:

- R1: $a\to b-c$ with $a,c$ nonadjacent: orient $b\to c$.
- R2: $a\to c\to b$ and $a-b$: orient $a\to b$.
- R3: $a-c\to b$, $a-d\to b$ with $c,d$ nonadjacent, and $a-b$: orient $a\to b$.
- R4: $a-b$, $a-c$, $c\to d\to b$, $a\cdots d$, with $c,b$ nonadjacent: orient $a\to b$.

Let $D$ be a DAG and $\Pi$ its pattern (its skeleton with exactly its v-structures oriented). (1) Closing $\Pi$ under R1–R3 yields the essential graph of $D$: every directed edge is directed alike in all DAGs Markov equivalent to $D$, and every undirected edge takes both orientations within the class. (2) Let $K$ be background knowledge given as required orientations of edges (a forbidden orientation $a\to b$ of an adjacent pair is the same as the required orientation $b\to a$), consistent with some DAG in the class of $D$. Orienting the edges required by $K$ in $\Pi$ and closing under R1–R4 yields the maximally oriented graph for $K$: its directed edges are directed alike in all DAGs of the class satisfying $K$, and each undirected edge takes both orientations among them.

## Expansion

Soundness: each rule orients an edge whose reverse would create a new unshielded collider or a directed cycle in every consistent DAG. Completeness without background knowledge: after closure under R1–R3 the undirected part is chordal with no configuration triggering R4, and every undirected edge can be oriented both ways in consistent extensions built from perfect elimination orderings. With background knowledge the same extension argument needs R4. A good expansion adds pages for patterns, the four rules, consistent extensions and the two completeness theorems.

## Depends on

- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)
- [Skeleton theorem under faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-law-oracle-of-faithful.md)

## Proof depends on

- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)
- [Andersson-Madigan-Perlman characterization of essential graphs](characterization-of-essential-graphs.md)

## Sources

- C. Meek, *Causal inference and causal explanation with background knowledge*, Proceedings of UAI 1995, 1995 (arXiv:1302.4972v1). Sections 2.2-2.3, Figure 1 and Theorems 2-4. <https://arxiv.org/abs/1302.4972v1>
