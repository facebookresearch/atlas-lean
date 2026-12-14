# Jayanti–Tan–Toueg n − 1 time and space lower bounds for nonblocking implementations

Any randomized nonblocking n-process implementation of a counter, fetch&add, bounded counter, LL/SC bit, compare&swap or single-writer snapshot from historyless objects and resettable consensus uses at least n − 1 base objects; deterministic nonblocking ones also need n − 1 steps in some operation.

**Theorem (Jayanti, Tan and Toueg, 2000).** Consider the following sequential object types: the *counter*, with operations $\mathrm{inc}$ (returning only an acknowledgment) and $\mathrm{read}$ (returning the number of preceding $\mathrm{inc}$ operations); *fetch&add*, with $\mathrm{faa}(v)$ returning the previous value and adding $v$ (fetch&increment is the case $v = 1$); the *modulo-$k$ counter* for $k \ge 2n$, with $\mathrm{inc}$ and $\mathrm{read}$ modulo $k$; the *LL/SC bit*; the *$k$-valued compare&swap object* for $k \ge n$; and the *single-writer snapshot object*, with $\mathrm{update}$ by each process of its own component and $\mathrm{scan}$. Let $A$ be the set of these types. Let $B$ consist of the historyless types, whose nontrivial operations leave a state independent of the state before them (such as read/write registers and swap registers), and *resettable consensus*, whose sequential state is $\bot$ or a value, where $\mathrm{propose}(v)$ sets the state to $v$ if it is $\bot$ and returns the state, and $\mathrm{reset}$ sets the state to $\bot$; both operations may be invoked by any process at any time. An implementation is *nonblocking* if in every infinite execution infinitely many operations complete; for randomized implementations, with probability $1$. Let $\mathcal{I}$ be a linearizable nonblocking implementation, for $n \ge 2$ processes, possibly randomized, of an object of a type in $A$ from objects of types in $B$. Then:

1. (space) $\mathcal{I}$ uses at least $n - 1$ base objects, even if randomized and even if the base objects have unbounded size;
2. (time, deterministic) if $\mathcal{I}$ is deterministic, then some operation on the implemented object performs at least $n - 1$ base-object operations in some execution.

The time bound uses that every solo execution of a deterministic nonblocking implementation terminates; for randomized implementations only the space bound is claimed, and randomized time is not compared with deterministic time.

## Expansion

The objects in $A$ are *perturbable*, the notion the source defines: for every execution and every process $p$ there is an extension by other processes, a perturbing sequence of operations, after which $p$'s operation run solo must return a different response; for example, $\mathrm{inc}$ operations perturb a $\mathrm{read}$, and $k \ge 2n$ or $k \ge n$ keeps the perturbation visible. The proof maintains a configuration in which $j$ processes cover $j$ distinct base objects, each poised to apply a nontrivial operation to its object. Running $p$ alone, if all its accesses were to covered objects, then after a perturbing sequence and a block of the poised operations, $p$ could not distinguish the two situations: for historyless base objects the block erases every trace of the perturbing sequence because their nontrivial operations overwrite the state, while for resettable consensus the source's construction uses poised $\mathrm{reset}$ operations followed by $\mathrm{propose}$ operations to restore a state independent of the perturbation, a block write alone being insufficient for such objects. Hence $p$ accesses an uncovered object, and the covering set grows; reaching $n - 1$ covered objects gives both bounds, the time bound coming from the number of objects accessed by a single solo operation, and the space bound surviving randomization because a covering set can be extended along positive-probability coin outcomes.

Key unstated prerequisites needed before this node is ready for formalization:

- The sequential specifications of the types in $A$, including the distinction between $\mathrm{inc}$ and fetch&increment.
- Historyless types and the sequential specification of resettable consensus.
- Nonblocking progress for deterministic and randomized implementations, and solo termination.
- Perturbable objects, covering configurations and the trace-erasing blocks for each base type.

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)
- [Atomic snapshot objects](../../shared-memory-objects/atomic-snapshot-objects.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)
- [Atomic snapshot objects](../../shared-memory-objects/atomic-snapshot-objects.md)

## Sources

- Prasad Jayanti, King Tan and Sam Toueg, "Time and Space Lower Bounds for Nonblocking Implementations", *SIAM Journal on Computing* 30(2), 2000, pp. 438–456, [https://doi.org/10.1137/s0097539797317299](https://doi.org/10.1137/s0097539797317299) (main theorem, stated in the abstract).
- Prasad Jayanti, King Tan and Sam Toueg, "Time and space lower bounds for non-blocking implementations (preliminary version)", *Proceedings of the 15th Annual ACM Symposium on Principles of Distributed Computing (PODC 1996)*, 1996, pp. 257–266, [https://doi.org/10.1145/248052.248105](https://doi.org/10.1145/248052.248105) (preliminary version; main theorem, stated in the abstract).
