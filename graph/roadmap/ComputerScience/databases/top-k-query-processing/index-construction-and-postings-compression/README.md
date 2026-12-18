# Index construction and postings compression

Building an inverted index from blocks of documents, and the optimality of Golomb codes for the gaps of its postings lists.

The documents of a [corpus](../boolean-retrieval-and-inverted-indexes/corpus.md) are numbered from $0$, while gap coding works on positive document identifiers; a postings list is gap coded after adding $1$ to each document number, which keeps it strictly increasing and makes its first gap positive. The gaps, the variable-byte, Elias gamma and Golomb codes, their prefix-freeness and the losslessness of gap coding are stated in the gap-coding subtopic of the parent topic.

- [Sorting term–document pairs yields the postings lists](sorting-term-document-pairs-yields-the-postings-lists.md)
- [Single-pass inversion yields the postings lists](single-pass-inversion-yields-the-postings-lists.md)
- [Merging block indexes yields the inverted index](merging-block-indexes-yields-the-inverted-index.md)
- [Optimality of Golomb codes for geometric distributions](optimality-of-golomb-codes-for-geometric-distributions.md)
