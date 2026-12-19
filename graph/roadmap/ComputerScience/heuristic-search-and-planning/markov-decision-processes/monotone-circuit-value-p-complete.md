# Monotone circuit value is P-complete

[Monotone circuit value with fan-in two](monotone-circuit-value.md) is P-complete under log-space many-one reductions. That is, the language of these circuits with true output belongs to P, and every decision problem in P has a log-space many-one reduction to this language.

## Depends on

- [Monotone circuit value with fan-in two](monotone-circuit-value.md)
- [P-completeness under log-space many-one reductions](p-completeness-under-log-space-reductions.md)

## Proof depends on

- [The Circuit Value Problem is P-complete](../../../TheoryOfComputation/completeness-other-classes/circuit-value-problem/cvp-p-complete.md): the starting problem, not itself a hardness result for the restriction
- [Composition of log-space many-one reductions](log-space-reductions-compose.md)

## Sources

- C. H. Papadimitriou and J. N. Tsitsiklis, *The Complexity of Markov Decision Processes*, Mathematics of Operations Research 12(3), 1987, §2, pp. 443–444 (log-space reducibility and the P-complete circuit problem with two earlier references per operation). <https://www.mit.edu/~jnt/Papers/J016-87-mdp-complexity.pdf>
- R. Greenlaw, H. J. Hoover and W. L. Ruzzo, *Limits to Parallel Computation: P-Completeness Theory*, Oxford University Press, 1995, §6.2, Theorems 6.2.1–6.2.2, pp. 78–80 (preservation of topological order and the construction computing a gate and its complement in parallel; the book states the results for $\mathrm{NC}^1$ many-one reductions). <https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf>
