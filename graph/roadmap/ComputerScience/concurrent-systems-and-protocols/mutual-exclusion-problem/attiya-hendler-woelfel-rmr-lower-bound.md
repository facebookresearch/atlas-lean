# Attiya–Hendler–Woelfel Ω(n log n) RMR lower bound for mutual exclusion

Every deadlock-free mutual exclusion algorithm for $n$ deterministic processes using reads, writes and comparison primitives has an execution, in which each process enters the critical section at most once, that incurs $\Omega(n \log n)$ remote memory references.

**Theorem (Attiya, Hendler and Woelfel, 2008).** Consider $n$ deterministic processes, each running on its own processor, in an asynchronous shared-memory system whose variables support read, write and comparison (conditional) primitives. Remote memory references (RMRs) are counted in either of two models: the cache-coherent (CC) model, under a write-through or a write-back coherence protocol, where RMRs are the coherence operations that protocol generates, as specified in the source (in particular, under write-through every write is an RMR even if the writer holds a cached copy, and a read is an RMR when the reader holds no valid cached copy); and the distributed shared-memory (DSM) model, where every variable is permanently local to one processor and every access to a remote variable is an RMR. All $n$ processes have distinct identifiers known to the algorithm; the lower bound is witnessed by executions in which all $n$ processes participate. Then every deadlock-free implementation of mutual exclusion (deadlock freedom being assumed under fair scheduling of processes that do not crash) has an execution, in which each process executes its entry section, its critical section and its exit section at most once, whose total RMR cost is $\Omega(n \log n)$, in both the CC and the DSM model.

The bound follows from a general one: every $n$-process algorithm that is *order encoding* (the final contents of shared memory determine the order in which the processes performed a designated operation) and *weakly obstruction-free* (a process that runs alone from a configuration in which every other process is idle, that is, has not started or has completed its operation, terminates) has an execution with $\Omega(n \log n)$ RMRs. The same lower bound holds for bounded counters and for store/collect objects.

## Expansion

The core argument (Theorem 1 for CC, Theorem 9 for DSM) constructs a set of $n!$ stylized executions, one for each permutation of the processes, in which the processes perform the designated operation in the order of the permutation, so that by order encoding different executions leave different final memory contents. Each execution is mapped to a transcript, a bit string from which the adversary's construction can be replayed, and the map is shown to be injective; the transcript records, for each *critical* event (an event that is an RMR in the model at hand), $O(1)$ bits describing which process takes it and how the construction proceeds, plus overhead linear in the number of critical events. Hence an execution with $r$ RMRs has a transcript of length $O(r + n)$, and injectivity on $n!$ executions forces $\log_2 n! = O(r + n)$, so some execution has $r = \Omega(n \log n)$ RMRs; counting permutations alone, without the injective $O(1)$-bit-per-critical-event code, would not give an RMR bound. Mutual exclusion is reduced to this by a wrapper: each process enters the critical section, increments a shared counter by a read and a write, exits and records the value it read (Lemma 10); the $i$-th process to enter records $i$, so the wrapper is order encoding, and deadlock freedom implies weak obstruction-freedom (Theorem 11).

The results are first proved for reads and writes; they extend to comparison primitives (such as compare-and-swap) and load-linked/store-conditional through a simulation of such primitives by reads and writes with constant RMR overhead, due to Golab, Hadzilacos, Hendler and Woelfel. The bound shows the $O(\log n)$ RMRs per passage of the Yang–Anderson algorithm to be best possible.

Key unstated prerequisites needed before this node is ready for formalization:

- The CC (write-through and write-back) and DSM cost models and the definition of an RMR
- Order-encoding algorithms, record and order operations, and weak obstruction-freedom
- The encoding of stylized executions by bit strings of length proportional to the number of critical operations, and the counting bound $\log_2 n! = \Omega(n \log n)$
- The constant-overhead simulation of comparison primitives and load-linked/store-conditional by reads and writes

## Depends on

- [The asynchronous shared-memory model](../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../shared-memory-objects/progress-conditions-for-concurrent.md)
- [The mutual exclusion problem](the-mutual-exclusion-problem.md)

## Proof depends on

- [The asynchronous shared-memory model](../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../shared-memory-objects/progress-conditions-for-concurrent.md)
- [The mutual exclusion problem](the-mutual-exclusion-problem.md)

## Sources

- Hagit Attiya, Danny Hendler and Philipp Woelfel, "Tight RMR lower bounds for mutual exclusion and other problems", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008)*, 2008, pp. 217–226, [https://doi.org/10.1145/1374376.1374410](https://doi.org/10.1145/1374376.1374410) (Section 2, model; Definitions 1 and 2; Theorems 1, 9 and 11; Lemma 10).
