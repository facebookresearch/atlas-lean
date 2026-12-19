# WAND traversal of scored postings

Fix an integer $k \ge 1$ and a finite set $q$ of query terms. Use the
inverted index of a finite corpus with distinct, linearly ordered document
identifiers. For each $t \in q$, the postings list contains the identifiers
of documents containing $t$, once each in increasing order. Give each such
posting for $d$ a real score $w(t,d) \ge 0$. Supply a nonnegative real
bound $U_t$ for each list, with $w(t,d) \le U_t$ at every posting.

Start each cursor at the beginning of its list and the top-$k$ queue empty.
Ignore exhausted cursors, including those of empty lists. At each step order
the live cursors by current identifier, allowing any order within ties. The
threshold $\theta$ is zero until the queue fills and then the last score in
rank order.

1. Sum the bounds $U_t$ in cursor order. Take the first prefix with sum
   strictly greater than $\theta$. If there is none, return the queue in
   rank order. Otherwise let $p$ be the identifier at the end of that prefix.
2. If the smallest current identifier is below $p$, take the last cursor
   with identifier below $p$. Advance it to its first remaining posting at
   or above $p$, or exhaust it if there is none. Restart at step 1 with the
   cursors reordered.
3. Otherwise sum $w(t,p)$ over **all** cursors at $p$, including any beyond
   the prefix. Offer $p$ and this score to the queue, which accepts only a
   score above $\theta$. Advance every cursor at $p$ by one posting and
   restart at step 1 with the cursors reordered.

## Depends on

- [Inverted index](boolean-retrieval-and-inverted-indexes/build-index.md)
- [Top-k queue for document scores](document-top-k-queue.md)

## Sources

- N. Tonellotto, C. Macdonald and I. Ounis, [*Efficient Query Processing for Scalable Web Search*](https://eprints.gla.ac.uk/174036/7/174036.pdf), Foundations and Trends in Information Retrieval, 2018, §2.1.1, manuscript pp. 12, 13 and 15; §3.1, equation (3.1) and manuscript pp. 35 and 36; §3.3, Algorithm 3.2, lines 1 to 31 and discussion on manuscript pp. 49 to 51.
