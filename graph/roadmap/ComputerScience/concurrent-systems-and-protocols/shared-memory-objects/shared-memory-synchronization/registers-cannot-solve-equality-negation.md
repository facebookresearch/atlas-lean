# Registers cannot solve two-process equality negation

No wait-free algorithm for two asynchronous processes solves equality negation using only atomic read/write registers.

## Depends on

- [Equality negation](equality-negation.md)
- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Proof depends on

- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Registers have consensus number one](../registers-have-consensus-number-one.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §3.2, Theorem 3.1, p. 8, and Appendix A, pp. 39–41.
