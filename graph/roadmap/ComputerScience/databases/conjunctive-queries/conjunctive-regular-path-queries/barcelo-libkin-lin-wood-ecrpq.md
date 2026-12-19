# Barcelo-Libkin-Lin-Wood: extended conjunctive regular path queries

For extended conjunctive regular path queries, which constrain tuples of paths by synchronous regular relations, deciding whether a tuple of nodes is an answer is PSPACE-complete in combined complexity and NL-complete in data complexity, while containment is undecidable.

**Theorem (Barceló, Libkin, Lin and Wood, 2012).** A *graph database* over a finite alphabet $\Sigma$ is a finite directed graph whose edges are labelled by letters of $\Sigma$. A *path* is a finite walk (nodes and edges may repeat, and length $0$ is allowed); its label is the word of its edge labels. An $m$-ary *regular relation* is a set $\mathcal R \subseteq (\Sigma^*)^m$ accepted by a synchronous finite automaton over the alphabet $(\Sigma \cup \{\bot\})^m$ that reads the $m$ words letter by letter in parallel, shorter words being padded at the end with $\bot$. An *extended conjunctive regular path query* (ECRPQ) is a formula

$$
q(\bar z) = \exists \bar y \, \Big( \bigwedge_{i=1}^{k} (x_i, \pi_i, y_i) \ \wedge \ \bigwedge_{j} \mathcal R_j(\pi_{j_1}, \dots, \pi_{j_{m_j}}) \Big),
$$

where $x_i, y_i$ are node variables, the $\pi_i$ are distinct path variables, each $\mathcal R_j$ is a regular relation given by its automaton, and $\bar z$ lists free node variables; it holds for a node assignment if there are paths $\rho_i$ from the node of $x_i$ to the node of $y_i$ whose labels satisfy every relation atom. The *evaluation problem* asks, given $G$, $q$ and a tuple $\bar c$ of nodes, whether $q$ holds for $\bar z \mapsto \bar c$; the *containment problem* asks, given ECRPQs $q_1, q_2$ with the same free node variables, whether every answer of $q_1$ is an answer of $q_2$ on every graph database. Then:

1. evaluation is $\mathsf{PSPACE}$-complete in combined complexity and, for every fixed ECRPQ, in $\mathsf{NL}$, being $\mathsf{NL}$-complete for some fixed ECRPQ;
2. containment of ECRPQs is undecidable.

## Expansion

For evaluation, after guessing the nodes for the existential variables, one guesses the $k$ paths synchronously, one letter of each path at a time (a path that has ended contributes $\bot$), while simulating all relation automata on the corresponding coordinates; a configuration consists of $k$ graph nodes and one state per relation automaton, so it has polynomial size, giving $\mathsf{PSPACE}$ in combined complexity and logarithmic space for a fixed query; hardness comes from intersection non-emptiness of finite automata and from directed reachability. Undecidability of containment is proved in the paper by a reduction from the Post correspondence problem that uses relations comparing paths letter by letter; plain synchronous regular relations alone, without the interaction with the conjunctive structure of the second query, have decidable emptiness, so the reduction must be taken from the paper.

Key unstated prerequisites needed before this node is ready for formalization:

- Synchronous (automatic) regular relations with end padding and their automata.
- Synchronous product evaluation of ECRPQs and $\mathsf{PSPACE}$-hardness of intersection non-emptiness of automata.
- The paper's reduction from the Post correspondence problem to containment of ECRPQs.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)

## Proof depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [Intersecting a regular relation with the suffix or subword relation is undecidable](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/regular-and-automatic-relations/intersecting-a-regular-relation-with-the-suffix.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)

## Sources

- P. Barceló, L. Libkin, A. W. Lin and P. T. Wood, "Expressive languages for path queries over graph-structured data", ACM Transactions on Database Systems 37(4) (2012), Article 31, [doi:10.1145/2389241.2389250](https://doi.org/10.1145/2389241.2389250) (complexity of ECRPQ evaluation and undecidability of containment).
