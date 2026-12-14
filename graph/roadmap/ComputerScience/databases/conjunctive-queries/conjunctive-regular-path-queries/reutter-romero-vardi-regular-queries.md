# Reutter-Romero-Vardi: containment of regular queries is 2EXPSPACE-complete

Regular queries, nonrecursive Datalog programs over graph databases extended with transitive closure of binary predicates, have a 2EXPSPACE-complete containment problem, one exponential above unions of conjunctive two-way regular path queries.

**Theorem (Reutter, Romero and Vardi, 2017).** A *graph database* over a finite alphabet $\Sigma$ is a finite directed edge-labelled graph, viewed as a relational structure with one binary relation per letter; for each letter $a$ the inverse relation $a^{-}$ is also available as a binary extensional predicate. A *regular query* is a nonrecursive Datalog program over these binary predicates, with intensional predicates of arbitrary arity, whose rule bodies may contain, besides ordinary atoms, *transitive closure atoms* $P^{+}(x, y)$ for binary predicates $P$ (extensional or intensional), with the usual semantics; the query is the relation computed for a distinguished goal predicate of some fixed arity $r \ge 0$. Every union of conjunctive two-way regular path queries (and every union of conjunctive nested two-way regular path queries) is expressible as a regular query. Deciding, given regular queries $\Pi_1, \Pi_2$ with goal predicates of the same arity, whether $\Pi_1(G) \subseteq \Pi_2(G)$ for every graph database $G$, is $2\mathsf{EXPSPACE}$-complete.

## Expansion

For the upper bound, a regular query is unfolded, exponentially in the worst case, into a union of conjunctive queries whose atoms are nested two-way regular path atoms, the nesting reflecting transitive closures of intensional predicates; shared variables between atoms are kept as variables of the conjunctive queries. Containment of such unions is then decided as for unions of C2RPQs: a counterexample is an expansion of the left query, expansions with nested tests are encoded as trees, and the set of encodings satisfying the right query is recognized by a two-way alternating tree automaton whose size is polynomial in the unfolded right query, hence exponential in $\Pi_2$; complementation, conversion and emptiness then cost one more exponential in space than in the C2RPQ case. The lower bound encodes runs of Turing machines using doubly exponential space, where nested transitive closures let a polynomial-size query compare cells of configurations of doubly exponential length.

Key unstated prerequisites needed before this node is ready for formalization:

- Nonrecursive Datalog with transitive closure atoms and its unfolding into unions of nested C2RPQs.
- The automata-based containment test for unions of C2RPQs via expansions and two-way alternating automata, and its extension to nesting.
- The encoding of doubly-exponential-space computations for the lower bound.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)

## Proof depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [Calvanese-De Giacomo-Lenzerini-Vardi: containment of conjunctive two-way RPQs is EXPSPACE-complete](calvanese-et-al-c2rpq-containment.md)
- [The class EXPSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/expspace.md)

## Sources

- J. L. Reutter, M. Romero and M. Y. Vardi, "Regular queries on graph databases", Theory of Computing Systems 61(1) (2017), pp. 31–83, [doi:10.1007/s00224-016-9676-2](https://doi.org/10.1007/s00224-016-9676-2) (2EXPSPACE-completeness of containment of regular queries, stated in the abstract).
