# Correctness of the disjunctive postings merge

Let $q$ be a finite set of terms and let $T_d$ be the set of terms in
document $d$ of a finite corpus with distinct, linearly ordered identifiers.
For each $t \in q$ take its postings from the inverted index, with a
nonnegative real score $w(t,d)$ at each posting for $d$.

The document-at-a-time merge emits exactly one pair for each document $d$
with $q \cap T_d \ne \varnothing$, in increasing identifier order, and no
other pairs. The pair for $d$ is

$$
\left(d,\sum_{t\in q\cap T_d}w(t,d)\right).
$$

This includes matches of score zero. If there is no match, including when
$q$ or the corpus is empty, the output is empty.

## Depends on

- [Inverted index](boolean-retrieval-and-inverted-indexes/build-index.md)
- [Document-at-a-time merge of scored postings](document-at-a-time-merge.md)

## Proof depends on

- [Postings are strictly increasing](boolean-retrieval-and-inverted-indexes/postings-pairwise-lt.md)
- [Postings list denotes the documents containing the term](boolean-retrieval-and-inverted-indexes/postings-to-finset.md)

## Sources

- N. Tonellotto, C. Macdonald and I. Ounis, [*Efficient Query Processing for Scalable Web Search*](https://eprints.gla.ac.uk/174036/7/174036.pdf), Foundations and Trends in Information Retrieval, 2018, §2.1.1, equation (2.1); §2.2.1, manuscript pp. 23 and 24, Algorithm 2.3 (disjunction); §2.2.2, manuscript p. 27, Algorithm 2.5 and its description (full score at each visit).
