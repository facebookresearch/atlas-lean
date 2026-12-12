# Andersson-Madigan-Perlman characterization of essential graphs

A partially directed graph is the essential graph of a Markov equivalence class of DAGs exactly when it is a chain graph with chordal chain components, no induced pattern a→b–c, and every arrow strongly protected.

**Theorem (Andersson–Madigan–Perlman).** For a DAG $D$ let $D^\ast$ be its essential graph: the graph on the same vertices with $a\to b$ if $a\to b$ in every DAG Markov equivalent to $D$, and $a-b$ if both orientations occur. A graph $G$ is $D^\ast$ for some DAG $D$ if and only if

1. $G$ is a chain graph (it has no partially directed cycle);
2. every chain component of $G$ is chordal when its edges are made undirected;
3. $G$ has no induced subgraph $a\to b-c$; and
4. every directed edge $a\to b$ of $G$ is strongly protected: it occurs in an induced subgraph of one of the four forms $c\to a\to b$, $a\to b\leftarrow c$, $a\to c\to b$ with $a\to b$, or $a-c_1\to b$, $a-c_2\to b$ with $c_1,c_2$ non-adjacent.

Moreover every DAG whose orientation of $G$ adds no new v-structure and no directed cycle is Markov equivalent to $D$.

## Expansion

Necessity uses the Verma–Pearl characterization: arrows of $D^\ast$ are compelled by v-structures and orientation propagation, which gives the protection patterns, and undirected components must admit acyclic orientations without new v-structures, which forces chordality. Sufficiency orients each chordal component by a perfect elimination ordering and checks that no v-structure or cycle appears. A good expansion adds pages for chain components, strong protection, and the consistent-extension lemma for chordal components.

## Depends on

- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)
- [Chickering's transformational characterization](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/refl-trans-gen-covered-reversal-of-marko.md)

## Proof depends on

- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)
- [Chickering's transformational characterization](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/refl-trans-gen-covered-reversal-of-marko.md)
- [A graph has a junction tree of its maximal cliques if and only if it is chordal](../graphoid-axioms-and-decomposable-models/junction-trees-exist-exactly-for-chordal-graphs.md)

## Sources

- S. A. Andersson, D. Madigan, M. D. Perlman, *A characterization of Markov equivalence classes for acyclic digraphs*, The Annals of Statistics 25(2):505-541, 1997. Theorem 4.1. <https://doi.org/10.1214/aos/1031833662>
