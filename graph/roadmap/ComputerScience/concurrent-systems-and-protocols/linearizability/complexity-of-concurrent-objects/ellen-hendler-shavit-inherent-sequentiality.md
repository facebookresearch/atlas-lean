# Ellen–Hendler–Shavit n − 1 stall lower bound for nonblocking counters, stacks and queues

In every obstruction-free linearizable n-process implementation of a fetch&increment counter, fetch&add, bounded counter, binary snapshot, compare&swap or binary LL/SC object from read-modify-write base objects, some single operation incurs at least n − 1 memory stalls; stacks and queues need n − 1 stalls or unboundedly many base objects per operation.

**Theorem (Ellen, Hendler and Shavit, 2012).** Base objects support arbitrary read-modify-write primitives, with no bound on their number or size; a primitive is *nontrivial* if it can change the value of the object. In an execution, an event $e$ of a process $p$ on a base object $B$ *incurs $k$ memory stalls*, where $k$ is the largest number such that the $k$ events immediately preceding $e$ all apply nontrivial primitives to $B$ and are performed by $k$ pairwise distinct processes other than $p$ (so the run counted stops at the first event that is trivial, on another object, by $p$, or by a process already counted); the stalls of an operation instance are the sum over its events. An implementation is *obstruction-free* if, after every finite execution, a process that runs alone completes its pending operation within finitely many of its own steps. All implementations are linearizable and shared by $n \ge 2$ processes.

1. For each of the following objects, every obstruction-free implementation from such base objects has an execution in which some single operation instance incurs at least $n - 1$ stalls: the unbounded counter with fetch&increment; fetch&add; the modulo-$m$ counter with fetch&increment, for $m \ge n$; the single-writer snapshot object with binary components; the $m$-valued compare&swap object, for $m \ge n$; and the binary LL/SC object.
2. For stacks and queues (with unbounded capacity and values from a set of at least two elements), every obstruction-free implementation from such base objects has at least one of the following properties: some execution contains a single pop or dequeue instance incurring at least $n - 1$ stalls; or, for every bound $b$, some execution contains a single pop or dequeue instance that accesses more than $b$ distinct base objects.

The source derives item 1 from a general theorem for a class of objects defined by a precise condition on continuations of operation instances; only the object-specific consequences listed above are stated here.

## Expansion

For item 1 the proof builds a *$k$-stall execution*: a $p$-free prefix after which disjoint sets $S_1, \dots, S_i$ of processes are poised to apply nontrivial events to distinct base objects $O_1, \dots, O_i$, followed by $p$ running its instance $\Phi$ solo; the scheduler lets the events of each set $S_j$ occur immediately before $p$'s first access to $O_j$, so $\Phi$ incurs $|S_1| + \dots + |S_i| = k$ stalls under the counting convention above, the stalling events being selected by the scheduler rather than whatever happens to precede $\Phi$. Starting from the largest $k \le n - 2$ for which a $k$-stall execution exists, one lets the remaining processes perform operations that, for each listed object, change $\Phi$'s response (for instance further increments for counters, with $m \ge n$ ensuring the change is visible modulo $m$); by indistinguishability, $\Phi$'s solo run after this arbitrary prefix must access some base object that the extra operations modify but no poised set covers, and choosing an extension in which a maximal number of processes are poised at that object produces a $(k + k')$-stall execution with $k' \ge 1$, a contradiction.

For item 2 a counter is simulated from a stack or queue: pre-filled with enough items, each pop or dequeue acts as a fetch&increment. If every pop or dequeue accessed at most $b$ distinct base objects, the simulation would bound the per-operation set of objects the item-1 argument can use, and the stall bound of item 1 transfers to the pops or dequeues; hence one of the two alternatives must hold.

Key unstated prerequisites needed before this node is ready for formalization:

- Read-modify-write base objects, nontrivial primitives, and the exact stall-counting convention.
- Obstruction-freedom as solo completion after arbitrary finite prefixes, and linearizability.
- The sequential specifications of the listed objects with their value-range restrictions.
- Construction of $k$-stall executions with scheduled stalls and the indistinguishability step.
- Simulation of a counter by a pre-filled stack or queue with bounded per-operation object access.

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

- Faith Ellen, Danny Hendler and Nir Shavit, "On the Inherent Sequentiality of Concurrent Objects", *SIAM Journal on Computing* 41(3), 2012, pp. 519–536, [https://doi.org/10.1137/08072646x](https://doi.org/10.1137/08072646x) (main results, stated in the abstract).
- Faith Ellen, Danny Hendler and Nir Shavit, "On the Inherent Sequentiality of Concurrent Objects", authors' accepted manuscript, [https://www.cs.bgu.ac.il/~hendlerd/papers/072646RRR.pdf](https://www.cs.bgu.ac.il/~hendlerd/papers/072646RRR.pdf) (Definitions 3.1, 4.1 and 5.1; Propositions 4.3–4.8; Theorem 5.2; Lemma 6.1; Theorem 6.2).
