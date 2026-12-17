# Serializable snapshot isolation commits only serializable histories

Every execution under serializable snapshot isolation has a serializable committed history: its dependency
serialization graph has no cycle.

Consider an execution of transactions that read and write data items under the basic form of
[serializable snapshot isolation](serializable-snapshot-isolation.md), and let $H$ be its committed history.
Let $\mathrm{DSG}(H)$ be the dependency serialization graph of $H$, as on the page
[Dangerous structures in non-serializable SI histories](../dangerous-structures-characterize-si-non-serializability.md):
its vertices are the committed transactions, and its edges are the wr-, ww- and rw-dependencies between them.
Then $\mathrm{DSG}(H)$ has no cycle. Hence $H$ is serializable: listing its committed transactions in any
topological order of $\mathrm{DSG}(H)$ gives a serial order equivalent to $H$, so $H$ is
[one-copy serializable](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md).

## Remarks

The source's claims beyond the statement above. The protocol can abort a transaction even when committing it
would have left a serializable history, because two consecutive rw-antidependencies need not lie on a cycle
(Ports and Grittner, Section 3.3, p. 1853, and Section 3.3.1, p. 1854); the page on
[dangerous structures](../dangerous-structures-characterize-si-non-serializability.md) gives such a history.

## Depends on

- [Serializable snapshot isolation](serializable-snapshot-isolation.md)
- [Dangerous structures in non-serializable SI histories](../dangerous-structures-characterize-si-non-serializability.md)
- [Multiversion histories and one-copy serializability](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation and the write-skew anomaly](../snapshot-isolation-and-the-write-skew-anomaly.md)

## Proof depends on

- [Dangerous structures in non-serializable SI histories](../dangerous-structures-characterize-si-non-serializability.md)
- [Serializable snapshot isolation](serializable-snapshot-isolation.md)
- [Snapshot isolation and the write-skew anomaly](../snapshot-isolation-and-the-write-skew-anomaly.md)
- [Multiversion serialization graph characterization of one-copy serializability](multiversion-serialization-graph-characterization-of-1sr.md)

## Sources

- D. R. K. Ports and K. Grittner, "Serializable Snapshot Isolation in PostgreSQL", *Proceedings of the VLDB
  Endowment* 5(12):1850–1861, 2012, [PDF](https://www.vldb.org/pvldb/vol5/p1850_danrkports_vldb2012.pdf):
  Section 3.1, p. 1853 (an acyclic serialization graph yields a serial order by topological sorting),
  Section 3.2, p. 1853 (Theorem 1, credited to Fekete et al., and Corollary 2: every cycle contains two
  consecutive rw-antidependencies between concurrent transactions) and Section 3.3, pp. 1853–1854 (aborting at
  every such structure therefore ensures serializable execution; SIREAD locks kept until every concurrent
  transaction has committed detect the antidependencies).
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil and D. Shasha, "Making Snapshot Isolation Serializable", *ACM
  Transactions on Database Systems* 30(2):492–528, 2005, [doi:10.1145/1071610.1071615](https://doi.org/10.1145/1071610.1071615),
  Theorem 2.1, as reproduced with its proof on Dennis Shasha's page for the paper,
  <https://cs.nyu.edu/~shasha/papers/serializablesnap>.
- M. J. Cahill, U. Röhm and A. D. Fekete, "Serializable Isolation for Snapshot Databases", *ACM Transactions on
  Database Systems* 34(4):Article 20, 2009, [doi:10.1145/1620585.1620587](https://doi.org/10.1145/1620585.1620587),
  Sections 2–4, Theorem 1 (not read; unverified).
