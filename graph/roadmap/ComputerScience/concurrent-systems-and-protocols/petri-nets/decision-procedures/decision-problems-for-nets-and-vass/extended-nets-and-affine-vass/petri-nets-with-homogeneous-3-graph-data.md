# Petri nets with homogeneous 3-graph data: well quasi-order or undecidability

Petri nets with data carry tokens labeled by elements of a fixed relational structure. For data from a strongly homogeneous 3-graph, either the structure admits a well quasi-order, making the standard problems decidable, or all of them, from coverability to termination and boundedness, are undecidable.

**Setting (Lasota and Piórkowski).** Fix a countably infinite relational structure $\mathbb{A}$ over a finite vocabulary with equality, the *data domain*. A *Petri net with data* $\mathbb{A}$ has finite disjoint sets of places $P$ and transitions $T$ and arcs $A \subseteq P \times T \cup T \times P$; arcs are labeled by pairwise disjoint finite nonempty sets of variables, and each transition by a first-order formula over the vocabulary of $\mathbb{A}$ whose free variables label arcs incident to it. A configuration is a finite multiset over $P \times \mathbb{A}$; a transition fires under a valuation of its variables satisfying its formula in $\mathbb{A}$, removing the tokens named by its input arcs and adding those named by its output arcs. The *standard problems* include termination, place non-emptiness (equivalently coverability), boundedness and inevitability, for a given net and initial configuration. $\mathbb{A}$ is *homogeneous* if every isomorphism between finite induced substructures extends to an automorphism, and *strongly homogeneous* if moreover its finite substructures have the strong amalgamation property. $\mathbb{A}$ *admits wqo* if for every well quasi-order $X$ the finite induced substructures of $\mathbb{A}$ labeled by $X$, ordered by label-increasing embedding, form a well quasi-order. A *3-graph* $(V, C_1, C_2, C_3)$ has three irreflexive symmetric binary relations such that every pair of distinct elements lies in exactly one of them.

**Theorem (Lasota and Piórkowski).** A strongly homogeneous 3-graph $\mathbb{G}$ either admits wqo, or all standard problems are undecidable for Petri nets with data $\mathbb{G}$.

When an effective homogeneous structure admits wqo, all standard problems are decidable by the theory of well-structured transition systems, so the theorem confirms, for strongly homogeneous 3-graphs, Lasota's wqo dichotomy conjecture between decidability and undecidability. For homogeneous graphs the dichotomy follows from the known classification of homogeneous graphs.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [A four-case reduction for homogeneous 3-graphs](three-graph-four-case-reduction.md)
- [Arbitrarily long induced paths yield an infinite path in a fixed color union](infinite-induced-path-in-color-union.md)

## Expansion

Complete the classification argument of Theorem 4: a strongly homogeneous 3-graph that does not admit wqo has arbitrarily long induced paths in $(V,C_i\cup C_j)$ for some fixed $i,j\in\{1,2,3\}$, allowing $i=j$. The four-case reduction supplies the initial split and gives the paths directly in case D. In case A, the remaining chain produces a two-edge path together with arbitrarily many isolated vertices, then with arbitrarily many isolated edges, then arbitrarily many disjoint copies of a two-edge path, and finally arbitrarily long induced paths. In cases B and C, establish the wqo-or-path conclusion using the structure of the clique components and of the graphs between the layers, respectively.

Give the net construction for a deterministic two-counter machine started with both counters zero. Represent a value $n$ by $n+2$ tokens carrying the distinct vertices of an induced path, with the two ends in separate places and the interior vertices together in a third place. Show that adjacency of the ends implements the zero test, that a decrement replaces the moving end by its adjacent interior vertex, and that an increment guesses a new end and checks by traversing the stored path that it extends the induced path. Prove that the halting place is markable exactly when the machine halts, allowing failed increment guesses to get stuck. The infinite-path lemma gives the path used to simulate an infinite machine computation. The remaining obligations are to prove that the constructed net terminates exactly when the machine halts and to justify the resulting undecidability of place non-emptiness, coverability, termination, boundedness, and inevitability.

## Sources

- Sławomir Lasota and Radosław Piórkowski, *WQO dichotomy for 3-graphs*, Information and Computation 275 (2020), article 104541, https://doi.org/10.1016/j.ic.2020.104541; the main theorem, the core theorem and the reduction from two-counter machines, read in arXiv:1802.07612v3.
