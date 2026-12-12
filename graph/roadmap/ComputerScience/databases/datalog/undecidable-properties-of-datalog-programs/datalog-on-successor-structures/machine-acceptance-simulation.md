# Simulating machine acceptance on an infinite successor structure

Fix an infinite successor structure $\mathcal B$. There is an effective translation of a Turing machine $M$ and its finite input word $w$ into a Datalog program over $\mathcal B$ with a nullary intensional symbol $\mathsf{accept}$ such that

$$
()\in \mathsf{accept}_\infty^{\Pi,\mathcal B}
\quad\Longleftrightarrow\quad
M\text{ reaches an accepting state on }w,
$$

where $\Pi$ is the translated program and $()$ is the empty tuple.

## Depends on

- [Successor structures](successor-structures.md)
- [Stage semantics for Datalog over a relational structure](stage-semantics.md)
- [Deterministic local one-tape machines](../../../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/machine.md)

## Proof depends on

No separate lemma is invoked in the source's simulation.

## Sources

- Martin Grohe and Goetz Schwandtner, [“The Complexity of Datalog on Linear Orders”](https://arxiv.org/pdf/0902.1179v2), *Logical Methods in Computer Science* 5(1:4), 2009, §4, p. 6 (input encoding and the acceptance predicate in the simulation preceding Lemma 4.1), and p. 7 (infinite successor structure, Proposition 4.3).
