# Datalog nonemptiness on an infinite successor structure is undecidable

Fix any infinite successor structure $\mathcal B=(B,S^{\mathcal B},N^{\mathcal B})$, with $S^{\mathcal B}$ the relation of consecutive elements and $N^{\mathcal B}$ the singleton containing the first element. There is no algorithm that, given a Datalog program $\Pi$ over $\mathcal B$ and an intensional symbol $P$ of $\Pi$, always halts and answers correctly whether $P_\infty^{\Pi,\mathcal B}$ is nonempty.

## Depends on

- [Successor structures](successor-structures.md)
- [Datalog nonemptiness over a fixed structure](fixed-structure-nonemptiness.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Simulating machine acceptance on an infinite successor structure](machine-acceptance-simulation.md)
- [The halting problem for single-tape machines is undecidable](../../../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Martin Grohe and Goetz Schwandtner, [“The Complexity of Datalog on Linear Orders”](https://arxiv.org/pdf/0902.1179v2), *Logical Methods in Computer Science* 5(1:4), 2009, §4, Proposition 4.3, p. 7; §2.3, p. 4 specifies the decision problem.
