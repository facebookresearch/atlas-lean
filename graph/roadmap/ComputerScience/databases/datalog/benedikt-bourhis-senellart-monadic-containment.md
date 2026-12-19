# Benedikt-Bourhis-Senellart: containment of monadic Datalog is 2EXPTIME-complete

Containment of a monadic Datalog program in a union of conjunctive queries, and containment between monadic Datalog programs, are 2EXPTIME-hard and hence 2EXPTIME-complete, which settles the complexity of problems that Cosmadakis, Gaifman, Kanellakis and Vardi showed decidable.

**Theorem (Benedikt, Bourhis and Senellart, 2012).** A *monadic Datalog program* has a Boolean (nullary) goal predicate, and every other intensional predicate is unary; extensional predicates have arbitrary arity, the extensional signature being part of the input. Programs are evaluated on finite databases over the extensional predicates.

1. Deciding, given a monadic Datalog program $\Pi$ and a Boolean union of conjunctive queries $Q$, whether $\Pi$ is contained in $Q$ is $2\mathsf{EXPTIME}$-complete.
2. Deciding, given two monadic Datalog programs $\Pi_1$ and $\Pi_2$, whether $\Pi_1$ is contained in $\Pi_2$ is $2\mathsf{EXPTIME}$-complete.

The $2\mathsf{EXPTIME}$ upper bound for containment of arbitrary Datalog programs in unions of conjunctive queries is the Chaudhuri–Vardi theorem on main; the new parts are the matching lower bound for monadic programs and the bounds for containment between monadic programs.

## Expansion

For item 2 the upper bound refines the tree-automata method: the set of expansion trees of $\Pi_1$ is regular, and the expansion trees whose canonical database satisfies $\Pi_2$ are recognized by an alternating tree automaton of exponential size, whose complement and emptiness test cost one more exponential. The lower bounds encode alternating exponential-space computations: the monadic program generates tree-shaped databases encoding computation trees, and a union of conjunctive queries of polynomial size, or a second monadic program, detects encoding errors between consecutive configurations, comparing counters of exponential range by conjunctive queries over the address bits.

Key unstated prerequisites needed before this node is ready for formalization:

- Proof trees of monadic Datalog programs and automata recognizing them.
- Alternating tree automata of exponential size and the cost of their emptiness test.
- Encodings of alternating exponential-space Turing machines with counters checked by conjunctive queries.

## Depends on

- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)

## Proof depends on

- [Containment of a Datalog query in a union of conjunctive queries is 2EXPTIME-complete](homomorphism-preservation-and-containment/containment-of-datalog-in-a-ucq-is-2exptime-complete.md)
- [Cosmadakis-Gaifman-Kanellakis-Vardi: boundedness and containment of monadic Datalog are decidable](cosmadakis-et-al-monadic-datalog.md)
- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)

## Sources

- M. Benedikt, P. Bourhis and P. Senellart, "Monadic Datalog containment", Automata, Languages, and Programming (ICALP 2012), Lecture Notes in Computer Science 7392, Springer, 2012, pp. 79–91, [doi:10.1007/978-3-642-31585-5_11](https://doi.org/10.1007/978-3-642-31585-5_11) (2EXPTIME-completeness of monadic Datalog containment in UCQs and in monadic Datalog).
