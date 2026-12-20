# Single-pass inversion yields the postings lists

Let a [corpus](../boolean-retrieval-and-inverted-indexes/corpus.md) of $N$ documents be given, and let $s$ be a finite sequence of pairs $(t, d)$ in which the term $t$ occurs in the
document $d$, containing each such pair exactly once and no other pair, in nondecreasing order of the document $d$. Process $s$ from left to right,
keeping a dictionary that maps terms to lists of documents and starts empty: at the pair $(t, d)$, if $t$ is not yet a key, add it with the empty list,
then append $d$ to the list of $t$. After the last pair, the keys are exactly the terms that occur in some document, and the list of each key $t$ is the
[postings list](../boolean-retrieval-and-inverted-indexes/postings.md) of $t$: the documents that contain $t$, in increasing document order.

## Depends on

- [Corpus](../boolean-retrieval-and-inverted-indexes/corpus.md)
- [Postings list](../boolean-retrieval-and-inverted-indexes/postings.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 4.3 (not read; unverified) (single-pass in-memory indexing: the term–docID pairs of the token stream are processed one by one; a term met for the first time is added to the dictionary with a new postings list, and each posting is added directly to the postings list of its term, with no sorting). <https://nlp.stanford.edu/IR-book/html/htmledition/single-pass-in-memory-indexing-1.html>
