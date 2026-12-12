# Simulating machine acceptance on an infinite successor structure

Fix an infinite successor structure $\mathcal B$, with enumeration $b_0,b_1,\ldots$. Let $M$ be a deterministic single-tape Turing machine with cells indexed by the natural numbers: the head starts at cell $0$ and a left move from cell $0$ leaves it there. There is an effective translation of $M$ and its finite input word $w$ into a Datalog program $\Pi$ over $\mathcal B$ with a nullary intensional symbol $\mathsf{accept}$ such that

$$
()\in \mathsf{accept}_\infty^{\Pi,\mathcal B}
\quad\Longleftrightarrow\quad
M\text{ reaches an accepting state on }w.
$$

Here $()$ is the empty tuple. Time $i$ and tape cell $j$ are addressed by $b_i$ and $b_j$, respectively.

## Depends on

- [Successor structures](successor-structures.md)
- [Stage semantics for Datalog over a relational structure](stage-semantics.md)
- [Acceptance by a machine with a right-infinite tape](right-infinite-tape-acceptance.md)

## Proof depends on

No separate lemma is invoked in the source's simulation.

## Sources

- Martin Grohe and Goetz Schwandtner, [“The Complexity of Datalog on Linear Orders”](https://arxiv.org/pdf/0902.1179v2), *Logical Methods in Computer Science* 5(1:4), 2009, §4, p. 6 (natural-number addresses for time and cells, input encoding and the acceptance predicate), and p. 7 (Proposition 4.3).
- Michael Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, §3.1, Definition 3.3 and the following computation conventions (the machine model).
