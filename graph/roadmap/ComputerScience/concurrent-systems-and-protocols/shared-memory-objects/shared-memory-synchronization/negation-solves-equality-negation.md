# One fresh negation object solves equality negation

For every integer $n \ge 2$, the following protocol solves equality negation for $P_0,\ldots,P_{n-1}$ with one shared `negation` object initially fresh. Write $x_i \in \{0,1,2\}$ for the private input of $P_i$. Process $P_0$ calls $\operatorname{negate}(0,x_0)$, while each $P_i$ with $1 \le i < n$ calls $\operatorname{negate}(1,x_i)$. Each process decides the bit its call returns.

## Depends on

- [Equality negation](equality-negation.md)
- [The negation object type](negation-object.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §3.2, pp. 7–8 (task), and §4.1, p. 9, paragraph following Figure 4.1 (protocol).
