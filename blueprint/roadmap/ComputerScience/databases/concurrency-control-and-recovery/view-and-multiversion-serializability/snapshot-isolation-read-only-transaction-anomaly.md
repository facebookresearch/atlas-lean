# Read-only transaction anomaly under snapshot isolation

Under snapshot isolation, adding a purely read-only transaction to a set of update transactions whose every update-only execution is serializable can produce a non-one-copy-serializable history.

Under *Snapshot Isolation* (SI; Fekete, O'Neil, and O'Neil, Definition 1.1), each transaction $T$ executes over a multiversion database by reading from the committed state as of its start time $\mathrm{start}(T)$ (seeing its own writes if it re-reads an item it wrote) and commits under the *First-Committer-Wins* rule: $T$ commits if and only if no concurrent transaction (overlapping $[\mathrm{start}(T), \mathrm{commit}(T)]$) has already committed a write to any item that $T$ writes.

**Theorem (Fekete–O'Neil–O'Neil Read-Only Anomaly, Section 3, Example 1.3).** There exist two update transactions $T_1, T_2$ and one read-only transaction $T_3$ over two items $x, y$ (initially $x_0 = 0, y_0 = 0$) such that:

**1. Update-only serializability.** Every SI execution consisting solely of $T_1$ and $T_2$ is one-copy serializable (their write sets $\{y\}$ and $\{x\}$ are disjoint and $T_1$ never reads $x$, so $T_2$ followed by $T_1$ is always an equivalent serial order when they overlap).

**2. Non-serializable three-transaction SI history.** Yet the SI-admissible history

$$
H_3 = r_2[x_0]\; r_2[y_0]\; r_1[y_0]\; w_1[y_1]\; c_1\; r_3[x_0]\; r_3[y_1]\; c_3\; w_2[x_2]\; c_2
$$

is *not* one-copy serializable: its unique multiversion serialization graph contains the cycle $T_2 \xrightarrow{rw} T_1 \xrightarrow{wr} T_3 \xrightarrow{rw} T_2$.

## Proof sketch

Verify SI admissibility of $H_3$: $T_1$ and $T_2$ read $(x_0, y_0)$ from the initial snapshot and write disjoint items ($y$ and $x$), so First-Committer-Wins allows both to commit; $T_3$ starts after $c_1$ and before $c_2$, so its snapshot legitimately sees $y_1$ and $x_0$, and $T_3$ writes nothing. Now check every version order $\ll$ on $H_3$: each item has only one non-initial version, so the unique version order has $x_0 \ll x_2$ and $y_0 \ll y_1$. In the [multiversion serialization graph](multiversion-serialization-graph-characterization-of-1sr.md) $\mathrm{MVSG}(H_3, \ll)$:

- $r_2[y_0]$ with $y_0 \ll y_1$ yields the rw-antidependency edge $T_2 \to T_1$;
- $r_3[y_1]$ yields the wr-reads-from edge $T_1 \to T_3$; and
- $r_3[x_0]$ with $x_0 \ll x_2$ yields the rw-antidependency edge $T_3 \to T_2$.

Thus $\mathrm{MVSG}(H_3, \ll)$ contains the $3$-cycle $T_2 \to T_1 \to T_3 \to T_2$ for the unique version order, so by [Theorem 5.4 of Bernstein–Hadzilacos–Goodman](multiversion-serialization-graph-characterization-of-1sr.md), $H_3$ is not 1SR.

## Depends on

- [Multiversion serialization graph characterization of one-copy serializability](multiversion-serialization-graph-characterization-of-1sr.md)
- [Multiversion histories and one-copy serializability](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation and the write-skew anomaly](../snapshot-isolation-and-the-write-skew-anomaly.md)

## Proof depends on

- [Multiversion serialization graph characterization of one-copy serializability](multiversion-serialization-graph-characterization-of-1sr.md)

## Sources

- A. Fekete, E. O'Neil and P. O'Neil, "A Read-Only Transaction Anomaly Under Snapshot Isolation", *ACM SIGMOD Record* 33(3):12–14, 2004, [doi:10.1145/1031570.1031573](https://doi.org/10.1145/1031570.1031573), Section 1 (Definition 1.1) and Section 3 (Example 1.3).
