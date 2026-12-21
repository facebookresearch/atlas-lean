# Soundness of Serializable Snapshot Isolation via dangerous-structure prevention

Serializable Snapshot Isolation (SSI) augments snapshot isolation with lightweight tracking of concurrent read–write antidependencies and guarantees one-copy serializability by aborting whenever a transaction participates as the pivot of two consecutive concurrent rw-antidependency edges.

Consider a multiversion concurrency-control protocol running Snapshot Isolation augmented with two boolean flags `inConflict` and `outConflict` per transaction and SIREAD locks recording read sets (including predicate ranges) of active and recently committed concurrent transactions. Whenever two concurrent transactions $T_a$ and $T_b$ exhibit a read–write antidependency $T_a \xrightarrow{rw} T_b$ ($T_a$ reads a version of an item that $T_b$ overwrites), SSI sets `T_a.outConflict = true` and `T_b.inConflict = true`. If any transaction $T$ has both `T.inConflict = true` and `T.outConflict = true` (making $T$ the pivot of a dangerous structure $T_1 \xrightarrow{rw} T \xrightarrow{rw} T_3$ where both pairs are concurrent), SSI aborts $T$ (or the later-committing participant if $T$ already committed).

**Theorem (Cahill–Röhm–Fekete SSI Soundness).** Every history $H$ whose committed transactions pass the SSI conflict-detection rule is one-copy serializable. (Because a dangerous structure is necessary but not sufficient for a cycle, SSI is conservative and may occasionally abort a serializable execution.)

## Expansion

This frontier umbrella node establishes the soundness of Serializable Snapshot Isolation and decomposes into the following atomic prerequisites:

- **Dangerous-structure prerequisite:** the theorem [Dangerous structures in non-serializable SI histories](../dangerous-structures-in-si-histories.md) (Fekete et al., 2005, Theorem 2.1), establishing that the fixed commit-order dependency serialization graph $\mathrm{DSG}(H)$ of a non-PL-3 SI history contains a cycle and every cycle in $\mathrm{DSG}(H)$ contains two consecutive concurrent rw-antidependency edges.
- **Item-only bridge from acyclic $\mathrm{DSG}(H)$ to one-copy serializability:** separate from the predicate-inclusive PL-3 result, prove for finite item-only multiversion histories without G1a or G1b and a fixed version order $\ll$ (with $x_0$ least) that every edge of $\mathrm{MVSG}(H, \ll)$ between non-initial committed transactions maps to a nonempty directed path in $\mathrm{DSG}(H)$ (item reads-from edges directly, $x_i \ll_x x_j$ via $\mathrm{i\text{-}ww}$ chains, and $x_j \ll_x x_i$ via the reader's immediate successor in $\ll_x$ followed by a possibly empty $\mathrm{i\text{-}ww}$ chain); hence any topological order of an acyclic $\mathrm{DSG}(H)$ (with $T_0$ placed first if omitted) respects the multiversion constraints of $\mathrm{MVSG}(H, \ll)$ and yields an equivalent one-copy serial history via [Topological orders of an acyclic multiversion serialization graph give one-copy serial equivalents](../acyclic-mvsg-topological-order-gives-one-copy-serial-history.md). Do not infer a predicate-inclusive equivalence for a fixed version order from the existential version order of 1SR.
- **SIREAD lock retention and flag invariants:** define SIREAD lock acquisition, retention until all concurrent transactions finish, and `inConflict`/`outConflict` flag updates, proving every concurrent rw-antidependency in a committed history sets both flags.
- **Pivot-abort soundness theorem:** prove that eliminating all pivots with both `inConflict` and `outConflict` set forbids every dangerous structure and hence implies acyclicity of $\mathrm{DSG}(H)$ (Isolation Level PL-3), and for item-only histories yields 1SR via the item-only bridge above (Cahill–Röhm–Fekete, 2009).

## Depends on

- [Multiversion serialization graph characterization of one-copy serializability](multiversion-serialization-graph-characterization-of-1sr.md)
- [Multiversion histories and one-copy serializability](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation and the write-skew anomaly](../snapshot-isolation-and-the-write-skew-anomaly.md)

## Proof depends on

- [Dangerous structures in non-serializable SI histories](../dangerous-structures-in-si-histories.md)
- [Snapshot isolation and the write-skew anomaly](../snapshot-isolation-and-the-write-skew-anomaly.md)
- [Multiversion serialization graph characterization of one-copy serializability](multiversion-serialization-graph-characterization-of-1sr.md)
- [Topological orders of an acyclic multiversion serialization graph give one-copy serial equivalents](../acyclic-mvsg-topological-order-gives-one-copy-serial-history.md)

## Sources

- M. J. Cahill, U. Röhm and A. D. Fekete, "Serializable Isolation for Snapshot Databases", *ACM Transactions on Database Systems* 34(4):Article 20, 2009, [doi:10.1145/1620585.1620587](https://doi.org/10.1145/1620585.1620587), Sections 2–4, Theorem 1.
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil and D. Shasha, "Making Snapshot Isolation Serializable", *ACM Transactions on Database Systems* 30(2):492–528, 2005, [doi:10.1145/1071610.1071615](https://doi.org/10.1145/1071610.1071615), Section 2, Theorem 2.1.
