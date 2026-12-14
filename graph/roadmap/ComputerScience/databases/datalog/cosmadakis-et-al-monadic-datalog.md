# Cosmadakis-Gaifman-Kanellakis-Vardi: boundedness and containment of monadic Datalog are decidable

For monadic Datalog programs, in which all intensional predicates are unary, both boundedness and containment on finite relational databases are decidable, by a theory of tree automata on expansion trees, whereas boundedness is undecidable for general Datalog.

**Theorem (Cosmadakis, Gaifman, Kanellakis and Vardi, 1988).** A Datalog program is *monadic* if all its intensional predicates are unary (extensional predicates may have any arity); databases are plain finite relational instances over the extensional predicates, without built-in order or other built-ins. A program $\Pi$ with goal predicate $G$ is *bounded* if there is $k$ such that, on every finite database, the bottom-up evaluation of $\Pi$ reaches its fixpoint for $G$ within $k$ stages (equivalently, $G$ is defined by a union of conjunctive queries). For monadic programs:

1. it is decidable whether a given program is bounded;
2. it is decidable, given two programs $\Pi_1, \Pi_2$ with goal predicates of the same arity, whether the query of $\Pi_1$ is contained in the query of $\Pi_2$ on every finite database.

## Expansion

Each program is described by the set of its expansion trees, and its query is the union of the conjunctive queries read off them; for monadic programs these trees form a regular tree language. Boundedness is not finiteness of the set of expansion trees, since a rule such as $P(x) \leftarrow P(x)$ produces arbitrarily deep but redundant expansions even for a bounded program: $\Pi$ is bounded iff there is $k$ such that every expansion tree's conjunctive query is contained in, that is receives a containment mapping from, the conjunctive query of some expansion tree of depth at most $k$. Cosmadakis, Gaifman, Kanellakis and Vardi express this through automata: the expansion trees whose conjunctive query is contained in the program (or in its expansions of bounded depth) are recognized by two-way alternating tree automata, which are converted into ordinary tree automata, and boundedness becomes a decidable boundedness question for these automata. Containment reduces in the same way to containment of tree automata; for the case of monadic programs with Boolean goals it also follows from the sharper $2\mathsf{EXPTIME}$ bound of Benedikt, Bourhis and Senellart.

Key unstated prerequisites needed before this node is ready for formalization:

- Proof (expansion) trees of Datalog programs and the union-of-conjunctive-queries semantics.
- Two-way alternating tree automata and their conversion to nondeterministic tree automata.
- The reduction of boundedness to a finiteness property of a regular tree language.

## Depends on

- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)

## Proof depends on

- [Boundedness of Datalog programs and queries is undecidable](boundedness-of-datalog-is-undecidable.md)
- [Containment of Datalog queries is undecidable](containment-of-datalog-queries-is-undecidable.md)
- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)
- [Bottom-up finite tree automata](../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Sources

- S. S. Cosmadakis, H. Gaifman, P. C. Kanellakis and M. Y. Vardi, "Decidable optimization problems for database logic programs", Proceedings of the 20th Annual ACM Symposium on Theory of Computing (STOC 1988), pp. 477–490, [doi:10.1145/62212.62259](https://doi.org/10.1145/62212.62259) (decidability of boundedness and of containment for monadic programs, stated in the abstract).
