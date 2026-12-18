# Serializable snapshot isolation

Serializable snapshot isolation (SSI) is a concurrency-control protocol that runs transactions under snapshot
isolation and, in addition, records the read–write antidependencies between concurrent transactions as they
arise, aborting a transaction whenever two recorded antidependencies meet in a chain. This page defines its
basic form, for transactions that read and write individual data items.

Transactions run under [snapshot isolation](../snapshot-isolation-and-the-write-skew-anomaly.md): each
transaction $T$ has a start time and, if it commits, a commit time; it reads, for each item, the version
committed most recently before its start, or its own earlier write of that item; and it commits only if no
concurrent transaction that committed first wrote an item that $T$ also writes. Two transactions are
*concurrent* when each starts before the other finishes, by committing or aborting.

SSI adds two rules to snapshot isolation.

1. **Recording antidependencies.** For distinct concurrent transactions $T$ and $T'$, the protocol records an
   edge $T \xrightarrow{rw} T'$ in either of two cases.
   - *The write comes first:* $T$ reads an item $x$ that has a version written by $T'$ which $T$ does not see,
     because $T'$ had not committed when $T$ started.
   - *The read comes first:* each read of an item $x$ by $T$ gives $T$ a *SIREAD lock* on $x$. A SIREAD lock
     blocks no operation, and it is kept after $T$ commits, until every transaction concurrent with $T$ has
     finished. When $T'$ writes $x$ while $T$ holds a SIREAD lock on $x$, the protocol records the edge.

   A recorded edge is kept until the end of the execution, also after both of its transactions have committed
   and their SIREAD locks have been released, except that an edge is discarded once one of its two
   transactions has aborted.
2. **Aborting at dangerous structures.** As soon as the recorded edges contain a chain
   $T_1 \xrightarrow{rw} T_2 \xrightarrow{rw} T_3$ of transactions none of which has aborted, where
   $T_1 = T_3$ is allowed, the protocol aborts one of $T_1$, $T_2$, $T_3$ that has not committed.

The *committed history* of an execution under SSI is the multiversion history formed by the operations of its
committed transactions, in the order in which they ran.

## Depends on

- [Snapshot isolation and the write-skew anomaly](../snapshot-isolation-and-the-write-skew-anomaly.md)
- [Multiversion histories and one-copy serializability](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)

## Sources

- D. R. K. Ports and K. Grittner, "Serializable Snapshot Isolation in PostgreSQL", *Proceedings of the VLDB
  Endowment* 5(12):1850–1861, 2012, [PDF](https://www.vldb.org/pvldb/vol5/p1850_danrkports_vldb2012.pdf):
  Section 3.3, pp. 1853–1854 (the protocol, its abort rule and the retention of SIREAD locks until every
  concurrent transaction has committed), Section 5.2, p. 1856 (the two ways an antidependency is detected,
  according to whether the write or the read comes first), Section 5.3, p. 1856 (each transaction's
  recorded antidependencies, and their removal when a transaction involved has aborted), Section 6 and
  Section 6.1, pp. 1857–1858 (the recorded antidependencies may have to be kept longer than the SIREAD
  locks) and Section 5.4, p. 1857 (aborting a transaction of
  the structure that has not committed).
- M. J. Cahill, U. Röhm and A. D. Fekete, "Serializable Isolation for Snapshot Databases", *ACM Transactions on
  Database Systems* 34(4):Article 20, 2009, [doi:10.1145/1620585.1620587](https://doi.org/10.1145/1620585.1620587)
  (not read; unverified).
