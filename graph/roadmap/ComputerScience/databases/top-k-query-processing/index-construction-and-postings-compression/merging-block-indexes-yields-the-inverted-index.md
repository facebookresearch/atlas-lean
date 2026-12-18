# Merging block indexes yields the inverted index

Let a [corpus](../boolean-retrieval-and-inverted-indexes/corpus.md) of $N$ documents be given, and split its documents into consecutive blocks
$B_1, \dots, B_r$: every document lies in exactly one block, and every document of $B_i$ precedes every document of $B_j$ when $i < j$. For a term $t$
and a block $B_i$, let $P_i(t)$ be the list of the documents of $B_i$ that contain $t$, in increasing document order, with the documents keeping their
numbers in the whole corpus. Then for every term $t$ the concatenation $P_1(t)\, P_2(t) \cdots P_r(t)$ is the
[postings list](../boolean-retrieval-and-inverted-indexes/postings.md) of $t$ in the whole corpus. So the
[inverted index](../boolean-retrieval-and-inverted-indexes/build-index.md) of the corpus is obtained by joining, term by term, the lists
$P_i(t)$ in block order.

## Depends on

- [Corpus](../boolean-retrieval-and-inverted-indexes/corpus.md)
- [Postings list](../boolean-retrieval-and-inverted-indexes/postings.md)
- [Inverted index](../boolean-retrieval-and-inverted-indexes/build-index.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 4.2 (not read; unverified) (blocked sort-based indexing parses the collection into blocks, inverts each block into an inverted index of one part of the collection, and merges the postings lists of each termID across the blocks into the final index; Figure 4.3) and Section 4.3 (not read; unverified) (single-pass in-memory indexing ends by merging its blocks into the final inverted index). <https://nlp.stanford.edu/IR-book/html/htmledition/blocked-sort-based-indexing-1.html>, <https://nlp.stanford.edu/IR-book/html/htmledition/single-pass-in-memory-indexing-1.html>
- J. Zobel and A. Moffat, *Inverted files for text search engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 5, "Merge-Based Inversion", pp. 14–16 (not read; unverified) (documents are indexed in memory into runs, each written to disk with its inverted lists in lexicographic order of the terms, and the runs are merged to give the final index). <http://people.eng.unimelb.edu.au/jzobel/fulltext/compsurv06.pdf>
