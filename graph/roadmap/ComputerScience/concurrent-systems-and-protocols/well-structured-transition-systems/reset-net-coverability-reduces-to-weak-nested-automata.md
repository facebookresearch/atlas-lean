# Coverability in reset nets reduces to nonemptiness of weak nested class memory automata

There is an algorithm that maps a [reset net](reset-net-coverability-is-ackermann-hard.md) $N$ with initial marking $\mathbf m_0$ and a marking $\mathbf m$ to a [nested data class memory automaton](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/nested-data-class-memory-automaton.md) $\mathcal A$ of level $2$ that is weak and has a one-letter alphabet, such that the language of $\mathcal A$ is not empty, that is, $\mathcal A$ accepts some data word, if and only if some marking $\mathbf m'\ge\mathbf m$ is reachable from $\mathbf m_0$ in $N$. If the markings and the arc multiplicities are given in unary, the algorithm, which writes the whole transition table of $\mathcal A$, runs in polynomial time. If they are given in binary, it is primitive recursive.

In the automaton each place $s$ has one active data value of level $1$, whose children with a certain memory are the tokens of $s$. A reset gives this value a memory that marks it as dead and takes a new value for $s$.

## Depends on

- [Nested data class memory automaton](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/nested-data-class-memory-automaton.md)
- [Coverability in reset nets is Ackermann-hard](reset-net-coverability-is-ackermann-hard.md), for reset nets and their coverability problem

## Proof depends on

- [Weak nested data class memory automata are well-structured](weak-nested-class-memory-automata-are-well-structured.md), item 1, for the supports of reachable configurations

## Expansion

Compare the automaton with the reduction in the proof of Theorem 9 of the source.

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and
  Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015,
  doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Theorem 9 (not read; unverified), for the hardness of emptiness.

The statement in this form and its proof are derived here.
