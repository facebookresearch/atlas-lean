# Attiya–Hillel–Milani: disjoint-access-parallel transactional memory cannot have invisible, always-successful read-only transactions

No strictly serializable transactional memory for at least three processes and two data items can be weakly disjoint-access parallel with invisible read-only transactions that always terminate successfully; under disjoint-access parallelism, some successful read-only transaction of t items must apply nontrivial primitives to at least t − 1 base objects.

**Theorem (Attiya, Hillel and Milani, 2011).** A software transactional memory (STM) is implemented by asynchronous processes from base objects supporting reads, writes and arbitrary read-modify-write primitives, possibly on several locations at once; a primitive is *nontrivial* if it may change the object. Transactions read and write data items; a transaction is *read-only* if its write set is empty, and a read-only transaction is *invisible* if it applies only trivial primitives. The STM is *strictly serializable* (committed transactions appear to execute sequentially in an order that respects the real-time order of non-overlapping transactions), and every transaction that runs alone from a quiescent configuration terminates successfully. Two transactions are *disjoint-access* if they are not connected in the conflict graph (transactions as vertices, an edge between two transactions that access a common data item) of the shortest execution interval containing both. The STM is *weakly disjoint-access parallel* if two processes concurrently contend on a base object (both have pending accesses to it, at least one nontrivial) only when their transactions are not disjoint-access, and *disjoint-access parallel* if two processes concurrently access a base object only when their transactions are not disjoint-access.

1. For systems with at least $3$ processes and at least $2$ data items, there is no weakly disjoint-access parallel strictly serializable STM with invisible read-only transactions in which read-only transactions always terminate successfully. (Some lower limit on processes is needed: with a single process every transaction runs serially, and an STM that executes transactions directly on the data is trivially disjoint-access parallel with invisible, always successful read-only transactions.)
2. In a strictly serializable disjoint-access parallel STM for $t + 1$ processes, with $t > 2$, in which all read-only transactions terminate successfully, there is an execution in which some read-only transaction of $t$ data items applies nontrivial primitives (writes included) to at least $t - 1$ distinct base objects. This is a worst-case statement about some reader in some execution, not about every successful read-only transaction: a read-only transaction running solo may terminate after only reading.

Since opacity implies strict serializability, both results hold for opaque STMs; the source also states variants for serializability and for snapshot isolation, which are not part of this statement.

## Expansion

The proofs build *flippable executions*: a read-only transaction reading $t$ items interleaved, one step at a time, with complete solo update transactions, each writing a new value to one item, executed by $t$ updater processes in rotation. Lemma 1 shows that the read-only transaction cannot terminate successfully in a flippable execution: swapping the position of two adjacent updates (a forward or backward flip) gives executions indistinguishable to the reader in which strict serializability would force different return values. Lemmas 2 and 3 show, using weak disjoint-access parallelism and invisibility, that any flippable execution can be extended by one more reader step and one more update, so an infinite execution arises in which the read-only transaction never terminates (Theorem 1). For the lower bound, the reader is no longer assumed invisible, and an adaptation of the extension argument under the stronger disjoint-access parallelism condition (Lemmas 4–6) shows that the reader must apply nontrivial primitives to at least $t-1$ base objects (Theorem 2).

The paper extends both results to serializability and to snapshot isolation. The theorem numbers above follow the authors' manuscript of the journal version.

Key unstated prerequisites needed before this node is ready for formalization:

- The STM model with base objects, trivial and nontrivial primitives, invisible read-only transactions and quiescent configurations
- Strict serializability (and opacity) of infinite executions
- Conflict graphs, disjoint-access transactions, and the weak and strong disjoint-access parallelism conditions
- Flippable executions and the indistinguishability arguments for forward and backward flips

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)

## Sources

- Hagit Attiya, Eshcar Hillel and Alessia Milani, "Inherent Limitations on Disjoint-Access Parallel Implementations of Transactional Memory", *Theory of Computing Systems* 49(4), 2011, pp. 698–719, [https://doi.org/10.1007/s00224-010-9304-5](https://doi.org/10.1007/s00224-010-9304-5) (main results, stated in the abstract).
- Hagit Attiya, Eshcar Hillel and Alessia Milani, "Inherent Limitations on Disjoint-Access Parallel Implementations of Transactional Memory", authors' manuscript of the journal version, [https://hagit.net.technion.ac.il/files/2015/09/AHM-DAP.pdf](https://hagit.net.technion.ac.il/files/2015/09/AHM-DAP.pdf) (Section 2, model; Definitions 1–3; Lemma 1; Theorems 1 and 2).
