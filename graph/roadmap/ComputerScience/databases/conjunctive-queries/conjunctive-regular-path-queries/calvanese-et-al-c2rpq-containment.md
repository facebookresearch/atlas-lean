# Calvanese-De Giacomo-Lenzerini-Vardi: containment of conjunctive two-way RPQs is EXPSPACE-complete

Containment of conjunctive two-way regular path queries, which may traverse edges backwards, is EXPSPACE-complete; the upper bound comes from two-way automata running over encodings of canonical databases, and the lower bound holds already for one-way queries.

**Theorem (Calvanese, De Giacomo, Lenzerini and Vardi, 2000).** A *graph database* over a finite alphabet $\Sigma$ is a finite directed graph with edges labelled by letters of $\Sigma$. Let $\Sigma^{\pm} = \Sigma \cup \{a^{-} : a \in \Sigma\}$. A *two-way path* from $u$ to $v$ is a finite walk $u = v_0, v_1, \dots, v_m = v$ ($m \ge 0$) in which each step $v_{i-1} \to v_i$ either follows an $a$-edge from $v_{i-1}$ to $v_i$, contributing the letter $a$, or follows an $a$-edge from $v_i$ to $v_{i-1}$ backwards, contributing $a^{-}$. A *conjunctive two-way regular path query* (C2RPQ) is $q(\bar x) \leftarrow \bigwedge_{i=1}^{k} (y_i \xrightarrow{L_i} z_i)$, where each $L_i \subseteq (\Sigma^{\pm})^*$ is given by a regular expression or an NFA, $\bar x$ is a tuple of head variables among the $y_i, z_i$, and an atom holds for an assignment of nodes if some two-way path from $y_i$ to $z_i$ has its label in $L_i$; a *CRPQ* is a C2RPQ whose languages use no letter $a^{-}$. Deciding, given C2RPQs $q_1, q_2$ with heads of the same arity, whether $q_1(G) \subseteq q_2(G)$ for every graph database $G$, is $\mathsf{EXPSPACE}$-complete, and it is $\mathsf{EXPSPACE}$-hard already when $q_1$ and $q_2$ are CRPQs.

## Expansion

An *expansion* of $q_1$ chooses for each atom a word $w_i = \ell_1 \cdots \ell_m \in L_i$ and builds the graph database consisting of a fresh path from $y_i$ to $z_i$ whose $j$-th step is an $a$-edge oriented forwards if $\ell_j = a$ and an $a$-edge oriented backwards if $\ell_j = a^{-}$; when $w_i = \varepsilon$ the nodes $y_i$ and $z_i$ are identified. Containment fails exactly when some expansion, with the head tuple of $q_1$, is not in the answer of $q_2$, because every database satisfying $q_1$ at a tuple receives a homomorphism from an expansion and C2RPQs are preserved under homomorphisms. Expansions are encoded as words over an alphabet recording the letters and the atom boundaries, the encodings of expansions of $q_1$ form a regular language of polynomial size, and the encodings on which $q_2$ holds at the head tuple are recognized by a two-way alternating automaton of polynomial size, which simulates the paths of $q_2$ moving back and forth on the encoding; converting it to a nondeterministic one-way automaton costs one exponential, and containment reduces to emptiness of an exponential-size automaton, decided in exponential space. The lower bound encodes runs of exponential-space Turing machines into expansions of a CRPQ, with a CRPQ $q_2$ detecting every possible error between consecutive configurations.

Key unstated prerequisites needed before this node is ready for formalization:

- Expansions (canonical databases) of C2RPQs with backwards edges and identified endpoints for empty words, and the reduction of containment to them.
- Two-way alternating word automata and their exponential conversion to one-way nondeterministic automata.
- The encoding of exponential-space computations in expansions of CRPQs for the lower bound.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [The class EXPSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [Chandra-Merlin containment criterion](../conjunctive-queries-and-the-chandra-merlin-theor/contained-iff-hom.md)
- [The class EXPSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/expspace.md)

## Sources

- D. Calvanese, G. De Giacomo, M. Lenzerini and M. Y. Vardi, "Containment of conjunctive regular path queries with inverse", Proceedings of the 7th International Conference on Principles of Knowledge Representation and Reasoning (KR 2000), Morgan Kaufmann, pp. 176–185 (main containment theorem and the lower bound for CRPQs).
- D. Calvanese, G. De Giacomo, M. Lenzerini and M. Y. Vardi, "Reasoning on regular path queries", ACM SIGMOD Record 32(4) (2003), pp. 83–92, [doi:10.1145/959060.959076](https://doi.org/10.1145/959060.959076) (survey presentation of EXPSPACE-completeness of containment for conjunctive two-way regular path queries).
