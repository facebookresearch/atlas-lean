# Equality negation

Let $n \ge 2$ be an integer. Each asynchronous process $P_0,\ldots,P_{n-1}$ has three initial states, one for each private input in $\{0,1,2\}$. The step rules and the convention for irrevocable binary decisions are the same as for wait-free binary consensus.

In *equality negation*, the following conditions apply whenever $P_1,\ldots,P_{n-1}$ all have the same input. For every execution:

- Each process taking infinitely many steps decides in a finite prefix.
- The processes among $P_1,\ldots,P_{n-1}$ that decide all give the same bit.
- If $P_0$ and $P_i$ both decide, where $1 \le i < n$, their bits agree if and only if their inputs differ.

If the inputs within $P_1,\ldots,P_{n-1}$ disagree, the task imposes no requirements.

## Depends on

- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §2.2, pp. 5–6, and §3.2, pp. 7–8.
