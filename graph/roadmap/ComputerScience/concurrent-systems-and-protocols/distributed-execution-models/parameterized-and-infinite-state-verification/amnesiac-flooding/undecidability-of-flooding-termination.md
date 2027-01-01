# Undecidability of termination for round-delayed amnesiac flooding

The input to RDAF-TERMINATION consists of a finite connected simple undirected graph $G=(V,E)$, a source $g_0\in V$ and a program computing a delay function $d:\mathbb N\times V\times E\to\{0,1\}$. It is promised that the program halts on every argument and that $d$ satisfies the finite delay property.

No algorithm halts on every such instance and correctly decides whether round-delayed amnesiac flooding from $g_0$ under $d$ ever reaches a round in which no vertex holds the message. Here an algorithm is a multi-stack Turing machine run on a natural-number encoding of the instance (the graph, the source and the text of the program), as in decidability by multi-stack machines.

## Depends on

- [Round-delayed amnesiac flooding](round-delayed-amnesiac-flooding.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting and termination of flooding on a triangle](halting-and-triangle-flooding.md)
- [The halting problem for single-tape machines is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- Oluwatobi Alafin, George B. Mertzios and Paul G. Spirakis, [*Round-delayed amnesiac flooding*](https://mertzios.net/papers/Jour/Jour_Round-Delayed-Amnesiac-Flooding.pdf), Theoretical Computer Science 1075 (2026), article 115956, §6, the decision problem on p. 13 and Theorem 5 on p. 14 (authors’ copy).
