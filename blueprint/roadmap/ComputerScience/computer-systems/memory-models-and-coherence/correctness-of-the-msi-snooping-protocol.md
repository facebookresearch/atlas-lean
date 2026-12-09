# The MSI snooping protocol maintains coherence

Consider one block and `n` cores with private write-back caches on a bus, running the baseline MSI snooping protocol with atomic requests and atomic transactions. A finite execution is a trace of bus transactions in their total bus order. Boundary `j` comes before transaction `j` and boundary `j + 1` after it; epoch `j` lists, in logical order, the local hits (loads and stores) between boundary `j` and transaction `j`, and the final epoch lists the hits after the last transaction. At each boundary each core is Modified (M), Shared (S) or Invalid (I), and it holds a cached copy exactly when it is not Invalid.

Assume that the trace starts cold, with every cache Invalid and holding no copy and memory holding `initial`, and that it follows the protocol:

- in each epoch, a load by a core in S or M returns that core's current copy, and a store by a core in M updates only that core's copy;
- in each transaction, a core in M supplies its resulting copy as the data, and otherwise memory supplies it; GetS, from a requester in I or S, leaves the requester in S with the data, writes the data to memory, moves a core in M to S with its resulting copy, and lets each other S copy stay or be evicted silently; GetM, from a requester in I or S, leaves the requester in M with the data, moves every other core to I with no copy and leaves memory unchanged; PutM, from a requester in M, writes the requester's resulting copy to memory, leaves the requester in I with no copy, and lets each S copy stay or be evicted silently; other cores in I stay in I.

Then:

- the snapshots of the epochs satisfy the [coherence invariants](cache-coherence-invariants.md) from `initial`, where the snapshot of epoch `j` has as start value the copy of the core in M at boundary `j`, or memory if there is none, as readable copies the boundary copies, as writer the core in M, and as end value that core's copy after the epoch's hits;
- at every boundary, a core in M is the only core not in I;
- every load returns the value of the last preceding store in this logical order, or `initial` if there is none.

## Sources

- D. J. Sorin, M. D. Hill and D. A. Wood, *A Primer on Memory Consistency and Cache Coherence*, Synthesis Lectures on Computer Architecture, Morgan & Claypool, 2011: Section 7.1 (snooping relies on a total order of coherence requests, with the sidebar example of Tables 7.3 and 7.4), and Section 7.2 (the baseline MSI snooping protocol, Figure 7.2 with its transitions, and the simple system model with atomic requests and atomic transactions of Section 7.2.2). The primer gives the correctness argument informally.
