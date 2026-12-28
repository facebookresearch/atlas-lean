# Angluin's observation-table theorem

Let $(S, E, T)$ be an observation table over a finite alphabet that is closed and consistent. Then the
acceptor $M(S, E, T)$ constructed from the table is a well-defined deterministic finite automaton
consistent with $T$, and every other deterministic finite automaton consistent with $T$ that has at most
as many states is isomorphic to $M(S, E, T)$.

## Depends on

- [Deterministic automata on words](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md)
- [Language of a deterministic automaton](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa-accepts.md)
- [Observation table for a regular language](exact-learning-from-queries/observation-table.md)
- [Closed observation table](exact-learning-from-queries/closed-observation-table.md)
- [Consistent observation table](exact-learning-from-queries/consistent-observation-table.md)
- [Acceptor of a closed and consistent observation table](exact-learning-from-queries/observation-table-acceptor.md)
- [Morphisms of DFAs](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/minimal-deterministic-automaton/dfahom.md)

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Inform. and Comput. 75 (1987) 87–106, Theorem 1 and Lemmas 2–4. <https://people.eecs.berkeley.edu/~dawnsong/teaching/s10/papers/angluin87.pdf>
