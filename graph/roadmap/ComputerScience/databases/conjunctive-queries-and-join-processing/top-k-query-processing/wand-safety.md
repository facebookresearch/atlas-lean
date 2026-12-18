# Safety of WAND for additive document scores

Let $q$ be a finite set of query terms, and let $k \ge 1$ be an integer.
In a finite corpus with distinct, linearly ordered identifiers, write $T_d$
for the terms in document $d$. Use its inverted index in increasing
identifier order. For each $t \in q$ fix a nonnegative real bound $U_t$ and
real posting scores $0 \le w(t,d) \le U_t$ for all $d$ containing $t$. Set

$$
s(d)=\sum_{t\in q\cap T_d}w(t,d).
$$

Rank pairs $(d,s(d))$ by decreasing score and, for equal scores, increasing
identifier. Use this order in both top-$k$ queues, with threshold zero
until full and strict comparison for admission. Use strict comparison also
for the WAND pivot.

WAND returns exactly the list obtained by feeding the exhaustive
document-at-a-time merge to the top-$k$ queue. Both outputs consist of
the first $k$ pairs with $s(d)>0$ in rank order, with their exact scores,
or all such pairs if fewer than $k$ exist. The list is empty if no score
is positive, including for an empty query or corpus.

## Depends on

- [Inverted index](boolean-retrieval-and-inverted-indexes/build-index.md)
- [Top-k queue for document scores](document-top-k-queue.md)
- [Document-at-a-time merge of scored postings](document-at-a-time-merge.md)
- [WAND traversal of scored postings](wand-traversal.md)

## Proof depends on

- [Correctness of the disjunctive postings merge](disjunctive-postings-merge-correctness.md)
- [Postings are strictly increasing](boolean-retrieval-and-inverted-indexes/postings-pairwise-lt.md)
- [Postings list denotes the documents containing the term](boolean-retrieval-and-inverted-indexes/postings-to-finset.md)

## Sources

- N. Tonellotto, C. Macdonald and I. Ounis, [*Efficient Query Processing for Scalable Web Search*](https://eprints.gla.ac.uk/174036/7/174036.pdf), Foundations and Trends in Information Retrieval, 2018, equation (2.1), Algorithm 2.5, §3.1, manuscript pp. 35 and 36, and §3.3, Algorithm 3.2, line 11, and the paragraph after Figure 3.3 (strict pivot test and ranking guarantee). The same survey (§3.3, opening paragraph under WAND, manuscript p. 48; bibliography, p. 114) credits WAND to Broder, Carmel, Herscovici, Soffer and Zien, CIKM 2003 (not read; unverified).
- S. Ding and T. Suel, [*Faster Top-k Document Retrieval Using Block-Max Indexes*](https://research.engineering.nyu.edu/~suel/papers/bmw.pdf), SIGIR 2011, §§2.3 and 2.6, Figure 2 (safety including scores and order; the pivot example uses a non-strict threshold).
- Apache Lucene 9.12.2, [*TopScoreDocCollector*](https://lucene.apache.org/core/9_12_2/core/org/apache/lucene/search/TopScoreDocCollector.html), class description (ranking convention only).
