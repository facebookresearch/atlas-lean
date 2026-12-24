# Wait-free binary consensus with nondeterministic objects

Let $n \ge 1$ be an integer. In the asynchronous shared-memory setting of Lo and Hadzilacos, a protocol fixes the initial state of each shared object. Each of the $n$ processes is deterministic: its local state selects the next object and operation, and that state and the response determine its next local state. A step performs the operation atomically, with any outcome allowed by the object type. A process can always take another step, including a dummy step after it halts.

In *binary consensus* each process has two initial states, one for each possible private input bit. Each process has disjoint sets of decision states for $0$ and $1$. Once it enters one of these sets, it stays in that set. The following requirements apply to every input assignment, every interleaving and every choice of allowed responses:

- At every finite prefix, all decisions agree and each decision is some process's input.
- In every infinite execution, each process that takes infinitely many steps decides in a finite prefix, regardless of the progress of the other processes.

The second condition is the wait-freedom requirement here.

## Depends on

- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Prefix-closed and total sequential specifications](../sequential-specifications-of-objects.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §§2.1–2.2, pp. 5–6 (steps and initial states), and §3.1, p. 7 (consensus).
