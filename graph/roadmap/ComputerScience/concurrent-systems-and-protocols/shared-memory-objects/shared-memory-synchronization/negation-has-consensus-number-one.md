# The negation type has consensus number one

The consensus number of `negation` is $1$. Even with arbitrarily many `negation` objects and atomic read/write registers, no choice of their initial states permits two processes to solve wait-free binary consensus.

## Depends on

- [The negation object type](negation-object.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Consensus number](../consensus-number.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Proof depends on

- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §§2.2–2.3, pp. 5–7 (initial states and resources), §7, p. 18, and §§7.2–7.3, pp. 20–25, Theorem 7.10.
