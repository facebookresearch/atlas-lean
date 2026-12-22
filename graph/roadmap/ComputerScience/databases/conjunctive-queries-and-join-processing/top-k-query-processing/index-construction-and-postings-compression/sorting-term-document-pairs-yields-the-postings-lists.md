# Sorting term–document pairs yields the postings lists

Let a [corpus](../boolean-retrieval-and-inverted-indexes/corpus.md) of $N$ documents be given, with its terms drawn from a linearly ordered set, and let
$P$ be the finite set of the pairs $(t, d)$ such that the term $t$ occurs in the document $d$. List the elements of $P$ in increasing order for the
lexicographic order that compares terms first and documents second. Then for every term $t$, the documents $d$ of the pairs $(t, d)$ of this list,
read in the order of the list, form the [postings list](../boolean-retrieval-and-inverted-indexes/postings.md) of $t$: the documents that contain $t$, in
increasing document order. A term that occurs in no document gets the empty list.

## Depends on

- [Corpus](../boolean-retrieval-and-inverted-indexes/corpus.md)
- [Postings list](../boolean-retrieval-and-inverted-indexes/postings.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 4.2 (not read; unverified) (the basic steps of index construction: collect the term–docID pairs, sort them with the term as the dominant key and the docID as the secondary key, and organize the docIDs of each term into its postings list; in blocked sort-based indexing, a block is inverted by sorting its pairs and collecting the pairs with the same termID into a postings list). <https://nlp.stanford.edu/IR-book/html/htmledition/blocked-sort-based-indexing-1.html>
- J. Zobel and A. Moffat, *Inverted files for text search engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 5, "Sort-Based Inversion", p. 14 (not read; unverified) (term–document triples created in document order and sorted into term order to generate the inverted file). <http://people.eng.unimelb.edu.au/jzobel/fulltext/compsurv06.pdf>
