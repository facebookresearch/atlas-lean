# Blind-write-free schedules collapse view and conflict serializability

A transaction performs a blind write when it writes a data item without having previously read it; for schedules free of blind writes, view serializability coincides with conflict serializability and is therefore decidable in polynomial time.

A schedule $S$ over committed standard transactions $\mathcal{T}$ is *without blind writes* (also called *restricted* or *read-before-write*) if for every write operation $w_i[x]$ in $S$, the same transaction $T_i$ executes a read $r_i[x]$ before $w_i[x]$ in $S$.

**Theorem (Blind-Write Collapse).** If a schedule $S$ has no blind writes, then $S$ is [view serializable](reads-from-final-writes-and-view-equivalence.md) if and only if $S$ is [conflict serializable](../../conflict-serializability/conflict-serializable.md). (In contrast, with blind writes allowed, deciding view serializability is [NP-complete](../../../../../TheoryOfComputation/np-hard-problems-beyond-graphs/concurrency-protection-and-code-generation/view-serializability/view-serializability-np-complete.md).)

## Proof sketch

One direction holds unconditionally by [conflict serializability strictly implies view serializability](conflict-serializability-strictly-implies-view-serializability.md). Conversely, suppose $S$ has no blind writes and is view equivalent to a serial schedule $S_{\mathrm{ser}}$. We show that every conflict edge $T_i \to T_j$ in the [precedence graph](../../conflict-serializability/precedence-graph.md) of $S$ respects the serial order of $S_{\mathrm{ser}}$ (so the precedence graph is acyclic and $S \in \mathrm{CSR}$ by [the serializability theorem](../../conflict-serializability/conflict-serializable-iff-is-acyclic.md)). Consider all writes to any fixed item $x$ in $S$ in the order $w_{i_1}[x], w_{i_2}[x], \dots, w_{i_m}[x]$. Since $S$ has no blind writes, each $T_{i_k}$ reads $x$ before $w_{i_k}[x]$. By induction on $k$ (checking whether $T_{i_k}$ reads $x$ from some $T_{i_r}$ with $r < k$), every write to $x$ is ordered in $S_{\mathrm{ser}}$ in the exact order $T_{i_1} < T_{i_2} < \cdots < T_{i_m}$: otherwise, letting $k$ be the first index out of order or using the final-write invariant on $w_{i_m}[x]$ contradicts identical reads-from. Once all writes on $x$ have the same order in $S$ and $S_{\mathrm{ser}}$, every read $r_j[x]$ reading from $w_{i_k}[x]$ must lie strictly between $w_{i_k}[x]$ and $w_{i_{k+1}}[x]$ in both $S$ and $S_{\mathrm{ser}}$, preserving all rw- and wr-conflict orders as well.

## Depends on

- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)
- [Conflict serializability strictly implies view serializability](conflict-serializability-strictly-implies-view-serializability.md)
- [The serializability theorem](../../conflict-serializability/conflict-serializable-iff-is-acyclic.md)

## Proof depends on

- [Conflict serializability strictly implies view serializability](conflict-serializability-strictly-implies-view-serializability.md)
- [The serializability theorem](../../conflict-serializability/conflict-serializable-iff-is-acyclic.md)

## Sources

- G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002, Section 3.8.
- C. H. Papadimitriou, "The Serializability of Concurrent Database Updates", *Journal of the ACM* 26(4):631–653, 1979, [doi:10.1145/322154.322158](https://doi.org/10.1145/322154.322158), Section 5 ("Restrictions on the Read and Write Sets"), Theorem 8.
