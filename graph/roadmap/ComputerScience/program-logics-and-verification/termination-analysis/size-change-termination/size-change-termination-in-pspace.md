# Size-change termination is in PSPACE

The size-change decision problem for graph sets belongs to PSPACE. There is a deterministic Turing machine that halts on every input and decides whether every infinite multipath has a thread with infinitely many strict arcs. Its space use is polynomial in the length of the explicit finite description of the control points, variables, transitions and labelled graphs.

## Depends on

- [The size-change decision problem for graph sets](size-change-decision-problem.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Composition of size-change graphs is associative](composition-of-size-change-graphs-is-associative.md)
- [Composed size-change graphs represent threads](composed-size-change-graphs-represent-threads.md)
- [Infinite Ramsey theorem](../../../../Combinatorics/ramsey-theory/structural-ramsey/infinite-ramsey-theorem.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../../TheoryOfComputation/complexity-classes/savitch.md)

## Sources

- A. M. Ben-Amram, [*Size-Change Termination, Monotonicity Constraints and Ranking Functions*](https://arxiv.org/pdf/1005.0253v5), Logical Methods in Computer Science 6(3:2), 2010, corrected edition, §1 (pp. 2–3, complexity of termination for a set of size-change graphs) and §4.4 (p. 16, proof of Theorem 4.14 for the more general constraint systems and the remark following it).
- S. Fogarty and M. Y. Vardi, [*Büchi Complementation and Size-Change Termination*](https://arxiv.org/pdf/1110.6183v3), Logical Methods in Computer Science 8(1:13), 2012, §2.3, Definition 2.13 and Theorem 2.1 (p. 10, closure test for graph sets).
