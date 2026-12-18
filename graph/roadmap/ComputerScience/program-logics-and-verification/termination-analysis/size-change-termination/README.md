# Size-change termination

The size-change principle of Lee, Jones and Ben-Amram: size-change graphs, the termination theorem, the closure characterization and its complexity.

- [Expr](expr.md)
- [Program](program.md)
- [Evaluates](evaluates.md)
- [Contains Call](contains-call.md)
- [Call](call.md)
- [Change](change.md)
- [Graph](graph.md)
- [Parameter](parameter.md)
- [Any Graph](any-graph.md)
- [Has Edge](has-edge.md)
- [Word](word.md)
- [Get?](get.md)
- [Map](map.md)
- [At Position](at-position.md)
- [Definitions](definitions.md)
- [Size-change graphs and size-change termination](size-change-graphs.md)
- [Size-change termination implies termination](size-change-termination-implies-termination.md)
- [Composition of size-change graphs is associative](composition-of-size-change-graphs-is-associative.md)
- [Composed size-change graphs represent threads](composed-size-change-graphs-represent-threads.md)
- [Closure characterization of size-change termination](closure-characterization-of-size-change-termination.md)
- [Size-change termination is PSPACE-complete](size-change-termination-is-pspace-complete.md)
- [The size-change decision problem for graph sets](size-change-decision-problem.md)
- [Size-change termination is in PSPACE](size-change-termination-in-pspace.md)
- [Size-change termination is PSPACE-hard](size-change-termination-pspace-hard.md)

## Complexity

The program formulation uses a safe graph for each call and considers call sequences from the entry function. The complexity bounds concern the test on the given graphs, not the construction or verification of safe graphs. For a set of graphs the test ranges over walks from any control point. The graph test is PSPACE-complete. The closure under composition can be exponentially large, and constructing it explicitly can take exponential time.

## Sources

- A. M. Ben-Amram, [*Size-Change Termination, Monotonicity Constraints and Ranking Functions*](https://arxiv.org/pdf/1005.0253v5), Logical Methods in Computer Science 6(3:2), 2010, corrected edition, §1 (pp. 2–3) and §§4.3–4.4 (pp. 15–16).
- S. Fogarty and M. Y. Vardi, [*Büchi Complementation and Size-Change Termination*](https://arxiv.org/pdf/1110.6183v3), Logical Methods in Computer Science 8(1:13), 2012, §2.3 (pp. 7–10, the two phases and the closure algorithm).
- Further reading: P. M. Neergaard, [*The Size-Change Principle of Termination*](https://www.cs.brandeis.edu/~cs117a/size-change-termination.pdf), Brandeis University lecture notes, Definition 4.5 and §5 (pp. 11–13).
- C. S. Lee, N. D. Jones and A. M. Ben-Amram, [*The size-change principle for program termination*](https://doi.org/10.1145/360204.360210), POPL 2001, pp. 81–92 (not read; unverified).
