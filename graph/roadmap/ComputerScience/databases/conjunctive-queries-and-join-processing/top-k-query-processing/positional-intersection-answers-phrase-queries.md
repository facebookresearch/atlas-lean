# Positional intersection answers phrase queries

Let a [positional index](positional-index.md) be given for a corpus of documents $1, \dots, N$, with the positions
$P_d(t)$ of each term $t$ in each document $d$, and let $t_1 t_2 \cdots t_k$, with $k \ge 1$, be a phrase query whose
terms need not be distinct. Consider the following procedure.

1. Intersect the document lists of the positional postings of $t_1, \dots, t_k$ in turn with the two-pointer merge of
   [Inverted index and sorted postings intersection](inverted-index-and-sorted-postings-intersection.md): first those
   of $t_1$ and $t_2$, then the result with that of $t_3$, and so on up to $t_k$.
2. For each document $d$ of the resulting list, intersect in the same way the lists
   $P_d(t_1) - 0, P_d(t_2) - 1, \dots, P_d(t_k) - (k - 1)$, where $P_d(t_i) - (i - 1)$ is the list $P_d(t_i)$ with
   $i - 1$ subtracted from each entry, and output $d$ if the intersection is nonempty.

The procedure outputs, in increasing order, exactly the documents that
[match the phrase query](phrase-query-match.md) $t_1 t_2 \cdots t_k$.

## Depends on

- [Positional index](positional-index.md)
- [Document matching a phrase query](phrase-query-match.md)
- [Inverted index and sorted postings intersection](inverted-index-and-sorted-postings-intersection.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, authors' online edition, Section 2.4.2 (a phrase query is processed by merging the postings of its terms and checking, in each common document, that the positions are compatible with the offsets of the terms in the query; worked example on satisfying phrase queries), <https://nlp.stanford.edu/IR-book/html/htmledition/positional-indexes-1.html>.
