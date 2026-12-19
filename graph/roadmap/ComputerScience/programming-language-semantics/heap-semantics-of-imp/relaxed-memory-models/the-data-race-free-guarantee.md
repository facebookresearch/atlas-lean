# Boehm–Adve: the data-race-freedom guarantee for a programming-language memory model

In the C++ memory model restricted to ordinary accesses, sequentially consistent atomics and locks, every consistent execution of a program without data races is sequentially consistent, and data races can be detected on sequentially consistent executions alone.

**Theorem (Boehm and Adve, 2008).** Consider programs whose memory actions are ordinary loads and stores (data operations), sequentially consistent atomic loads, stores and read-modify-writes, and lock and unlock operations; low-level atomics with weaker memory-order arguments are excluded. A *program execution* consists of thread executions (memory actions with the per-thread sequenced-before partial order), a map $W$ sending each atomic load, atomic read-modify-write and lock acquisition to the write or release it observes, and a total order $<_S$ on all atomic and lock operations. An acquire (atomic load, atomic read-modify-write, lock) $b$ synchronizes with a release (atomic store, atomic read-modify-write, unlock) $a$ on the same location when $W(b) = a$, and happens-before $<_{hb}$ is the transitive closure of sequenced-before and synchronizes-with. The execution is *consistent* when (1) each thread execution is a correct sequential execution given the values read; (2) $<_S$ contains $<_{hb}$ restricted to the operations it orders; (3) each ordinary load reads from a visible side effect, an update $a$ to its location with $a <_{hb}$ the load and no update $c$ to that location with $a <_{hb} c <_{hb}$ the load; (4) each atomic load or read-modify-write reads from the last preceding update to its location in $<_S$; (5) the operations on each lock are totally ordered by $<_{hb}$, alternate between lock and unlock, and each unlock is performed by the thread holding the lock. Two actions *conflict* when they access the same location and at least one is a store, atomic store or atomic read-modify-write. Each location is either atomic, accessed only by atomic operations, or ordinary, accessed only by data operations. A consistent execution has a *data race* when it contains two conflicting data operations unordered by $<_{hb}$. Then:

1. If no consistent execution of a program contains a data race, every consistent execution is sequentially consistent: there is a total order $<_T$ on its actions, extending $<_{hb}$ and $<_S$, in which every load and read-modify-write reads from the last preceding write to the same location.
2. If some consistent execution of a program contains a data race, then some sequentially consistent execution of the program contains two conflicting actions neither of which happens before the other, so data-race freedom can be checked on sequentially consistent executions.

## Expansion

Part 1: extend the acyclic union of $<_{hb}$ and $<_S$ to a total order $<_T$. Atomic and lock operations already read correctly in $<_T$, because $<_T$ agrees with $<_S$. For an ordinary load $L$ reading from a store $S_s$, suppose a store $S_b$ to the same location lies between them in $<_T$. All three actions conflict and there is no race, so they are pairwise ordered by happens-before, necessarily as $S_s <_{hb} S_b <_{hb} L$, which contradicts $S_s$ being a visible side effect of $L$.

Part 2: take the longest prefix of $<_T$ without a race. It is a prefix of a sequentially consistent execution, because every load in it reads from a write in it; the next action is an ordinary access that races with an earlier action, and adjusting its read value to the last write in the prefix gives a sequentially consistent execution exhibiting the race. Together the two parts show that the happens-before formulation agrees with the definition of the model by sequentially consistent executions, where a program with a race between adjacent conflicting actions has undefined behaviour. The store-buffering outcome in which two threads each read the initial value after writing the other's location is excluded for sequentially consistent atomics by the total order $<_S$, which is why weaker atomics fall outside the theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Thread executions with sequenced-before, the map $W$, the order $<_S$ and the derived happens-before relation.
- The five consistency conditions, conflicting actions and the two notions of data race.
- Sequentially consistent executions as interleavings in which reads see the latest preceding write, and the extension of an acyclic relation to a total order.
- The longest race-free prefix argument relating races in consistent executions to races in sequentially consistent executions.

## Depends on

- [The sequentially consistent machine](../../../concurrent-systems-and-protocols/weak-memory-models/the-sequentially-consistent-machine.md)

## Proof depends on

- [The sequentially consistent machine](../../../concurrent-systems-and-protocols/weak-memory-models/the-sequentially-consistent-machine.md)

## Sources

- H.-J. Boehm and S. V. Adve, "Foundations of the C++ concurrency memory model", *Proceedings of the 29th ACM SIGPLAN Conference on Programming Language Design and Implementation (PLDI 2008)*, 68–78, [https://doi.org/10.1145/1375581.1375591](https://doi.org/10.1145/1375581.1375591) (Section 2 for the model by sequentially consistent executions, Section 6 for the happens-before model and consistency conditions, Theorem 7.1 and Theorem 8.1).
