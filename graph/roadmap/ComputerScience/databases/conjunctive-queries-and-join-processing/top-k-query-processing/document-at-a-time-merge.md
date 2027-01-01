# Document-at-a-time merge of scored postings

Let a finite corpus have distinct, linearly ordered document identifiers.
Let $q$ be a finite set of query terms. For each $t \in q$ use its postings
list from the inverted index: the identifiers of the documents containing
$t$, once each in increasing order. A posting for document $d$ carries a
nonnegative real contribution $w(t,d)$ for this query.

Start a cursor at the first entry of each list, treating an empty list as
exhausted. While a cursor remains live, let $d$ be the smallest current
identifier and let $M$ be the set of terms whose cursors show $d$. Emit

$$
\left(d,\sum_{t\in M}w(t,d)\right)
$$

and advance each cursor in $M$ by one entry. A cursor past the last entry
is exhausted. The merge returns the sequence emitted, before any selection
by score. With no postings it returns the empty sequence.

## Depends on

- [Inverted index](boolean-retrieval-and-inverted-indexes/build-index.md)

## Sources

- N. Tonellotto, C. Macdonald and I. Ounis, [*Efficient Query Processing for Scalable Web Search*](https://eprints.gla.ac.uk/174036/7/174036.pdf), Foundations and Trends in Information Retrieval, 2018, §2.1.1, equation (2.1) and manuscript p. 15; §2.2.2, Algorithm 2.5, lines 2 to 13 (pairs passed to the queue).
