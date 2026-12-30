# Serializable snapshot isolation commits only serializable histories

Every execution under serializable snapshot isolation has a serializable committed history: its dependency
serialization graph has no cycle.

Consider an execution of transactions that read and write data items under the basic form of
[serializable snapshot isolation](serializable-snapshot-isolation.md), and let $H$ be its committed history.
It is a finite multiversion history with the conventions of the page
[Multiversion serialization graph characterization of one-copy serializability](multiversion-serialization-graph-characterization-of-1sr.md):
an initial transaction $T_0$, counted as committed, writes a version $x_0$ of every item $x$; each committed
transaction writes at most one version of each item; and each read returns one version of its item written
earlier. Order the versions of each item $x$ by the commit order of the transactions that wrote them, with
$x_0$ first; under snapshot isolation two writers of $x$ that both commit are never concurrent. The version
*after* a version of $x$ is the next one in this order.

The *dependency serialization graph* $\mathrm{DSG}(H)$ has the committed transactions of $H$, $T_0$ included,
as vertices, and an edge $T_i \to T_j$ between distinct transactions $T_i \ne T_j$ whenever, for some item
$x$, one of the following holds:

- a *wr-dependency*: $T_j$ reads the version of $x$ written by $T_i$;
- a *ww-dependency*: $T_j$ writes the version of $x$ after the one written by $T_i$;
- an *rw-antidependency*: $T_i$ reads a version of $x$ and $T_j$ writes the version after it.

This is the graph of the page
[Dangerous structures in non-serializable SI histories](../dangerous-structures-in-si-histories.md).
Then $\mathrm{DSG}(H)$ has no cycle. Hence $H$ is serializable: listing its committed transactions in any
topological order of $\mathrm{DSG}(H)$ gives a serial order equivalent to $H$, so $H$ is
[one-copy serializable](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md).

## Remarks

The source's claims beyond the statement above. The protocol can abort a transaction even when committing it
would have left a serializable history, because two consecutive rw-antidependencies need not lie on a cycle
(Ports and Grittner, Section 3.3, p. 1853, and Section 3.3.1, p. 1854). For example, under snapshot isolation let
$T_1$, $T_2$, $T_3$ start together, where $T_1$ reads $x$, $T_2$ reads $y$ and writes $x$, $T_3$ writes $y$, and all
three commit. Then $T_1 \to T_2$ and $T_2 \to T_3$ are consecutive rw-antidependencies, yet the graph has no cycle and
the history is serializable in the order $T_1, T_2, T_3$.

## Depends on

- [Serializable snapshot isolation](serializable-snapshot-isolation.md)
- [Dangerous structures in non-serializable SI histories](../dangerous-structures-in-si-histories.md)
- [Multiversion histories and one-copy serializability](../remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Multiversion serialization graph characterization of one-copy serializability](multiversion-serialization-graph-characterization-of-1sr.md)
- [Snapshot isolation and the write-skew anomaly](../snapshot-isolation-and-the-write-skew-anomaly.md)

## Proof depends on

- [Dangerous structures in non-serializable SI histories](../dangerous-structures-in-si-histories.md)
- [Serializable snapshot isolation](serializable-snapshot-isolation.md)
- [Snapshot isolation and the write-skew anomaly](../snapshot-isolation-and-the-write-skew-anomaly.md)
- [Multiversion serialization graph characterization of one-copy serializability](multiversion-serialization-graph-characterization-of-1sr.md)
- [Topological orders of an acyclic multiversion serialization graph give one-copy serial equivalents](../acyclic-mvsg-topological-order-gives-one-copy-serial-history.md)

## Expansion

Take the version order above. Show that each edge of the multiversion serialization graph gives a directed
path in $\mathrm{DSG}(H)$: a wr-dependency, a chain of ww-dependencies, or an rw-antidependency to the writer of
the next version, followed by ww-dependencies if needed. If the transaction that reads is itself that writer,
the path is the chain of ww-dependencies from it. Hence, if $\mathrm{DSG}(H)$ is acyclic, so is the multiversion
serialization graph, every topological order of the first is one of the second, and $H$ is one-copy
serializable.

## Sources

- D. R. K. Ports and K. Grittner, "Serializable Snapshot Isolation in PostgreSQL", *Proceedings of the VLDB
  Endowment* 5(12):1850–1861, 2012, [PDF](https://www.vldb.org/pvldb/vol5/p1850_danrkports_vldb2012.pdf):
  Section 3.1, p. 1853 (the wr-, ww- and rw-dependency edges of the serialization graph, and an acyclic
  graph yields a serial order by topological sorting), Section 3.2, p. 1853 (a ww-dependency joins a
  transaction that committed to one that began after it; Theorem 1, credited to Fekete et al., and
  Corollary 2: every cycle contains two consecutive rw-antidependencies between concurrent transactions)
  and Section 3.3, pp. 1853–1854 (aborting at every such structure therefore ensures serializable
  execution; SIREAD locks kept until every concurrent transaction has committed detect the
  antidependencies).
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil and D. Shasha, "Making Snapshot Isolation Serializable", *ACM
  Transactions on Database Systems* 30(2):492–528, 2005, [doi:10.1145/1071610.1071615](https://doi.org/10.1145/1071610.1071615),
  Theorem 2.1, as reproduced with its proof on Dennis Shasha's page for the paper,
  <https://cs.nyu.edu/~shasha/papers/serializablesnap>.
- M. J. Cahill, U. Röhm and A. D. Fekete, "Serializable Isolation for Snapshot Databases", *ACM Transactions on
  Database Systems* 34(4):Article 20, 2009, [doi:10.1145/1620585.1620587](https://doi.org/10.1145/1620585.1620587),
  Sections 2–4, Theorem 1 (not read; unverified).
