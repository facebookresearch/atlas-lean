# L* termination, correctness and query bound

Let $U$ be a regular language over a finite alphabet $\Sigma$ whose minimal DFA has $n$ states, presented by a
minimally adequate teacher whose counterexamples have length at most $m$. Angluin's algorithm $L^*$ terminates
and outputs a DFA isomorphic to the minimal DFA of $U$. It makes at most $n$ equivalence queries and a number of
membership queries polynomial in $\lvert\Sigma\rvert$, $n$ and $m$, and its running time, counting each query as one
step, is polynomial in $\lvert \Sigma \rvert$, $n$ and $m$ (Angluin, Theorem 6; for a fixed alphabet, polynomial in
$m$ and $n$).

## Depends on

- [Deterministic automata on words](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md)
- [Language of a deterministic automaton](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa-accepts.md)
- [Regular languages](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [The Nerode automaton](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/nerode-dfa.md)
- [Morphisms of DFAs](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/minimal-deterministic-automaton/dfahom.md)
- [Minimally adequate teacher for a regular language](minimally-adequate-teacher.md)
- [Angluin's L* algorithm](l-star-algorithm.md)

## Proof depends on

- [Angluin's observation-table theorem](../angluin-s-observation-table-theorem.md)

## Sources

- Learning Regular Sets from Queries and Counterexamples (Angluin, Inf. Comput. 1987), Berkeley course copy — Angluin; Information and Computation, Theorem 6. <https://people.eecs.berkeley.edu/~dawnsong/teaching/s10/papers/angluin87.pdf>
