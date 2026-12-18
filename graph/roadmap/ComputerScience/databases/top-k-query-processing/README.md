# Top-k query processing

- [Graded sorted lists](graded-lists.md)
- [Aggregate grade](aggregate.md)
- [Top-k answer](is-top-k.md)
- [Top-k choice among a finite set](is-top-kamong.md)
- [Row of graded sorted lists](row.md)
- [Objects seen in the first rounds](seen.md)
- [Threshold value](threshold.md)
- [Run of the threshold algorithm](threshold-run.md)
- [Stopping rule of the threshold algorithm](stopping-rule-holds.md)
- [Correctness of the threshold algorithm for top-k aggregation](correctness-of-the-threshold-algorithm-for-top-k-aggregation.md)
- [Positional indexes and phrase/proximity queries](positional-indexes-and-phrase-proximity-queries.md)
- [Top-k retrieval with additive scores; WAND safety](top-k-retrieval-with-additive-scores-wand-safety.md)
- [Intersect Postings Tests](intersect-postings-tests.md)
- [Inverted index and sorted postings intersection](inverted-index-and-sorted-postings-intersection.md)

## Subtopics

The topic below treats Boolean queries over a corpus and the inverted index that answers them through its postings lists.

- [Boolean retrieval and inverted indexes](boolean-retrieval-and-inverted-indexes/README.md)

## Sorted postings intersection

- [Intersect Postings](intersect-postings.md)

## Index construction and postings compression

Building an inverted index from blocks of documents, and storing its postings lists as gaps coded with variable-length prefix codes.

- [Sorting term–document pairs yields the postings lists](sorting-term-document-pairs-yields-the-postings-lists.md)
- [Single-pass inversion yields the postings lists](single-pass-inversion-yields-the-postings-lists.md)
- [Merging block indexes yields the inverted index](merging-block-indexes-yields-the-inverted-index.md)
- [Gaps of a strictly increasing list](gaps-of-a-strictly-increasing-list.md)
- [Variable byte code](variable-byte-code.md)
- [The variable byte code is prefix-free](variable-byte-code-is-prefix-free.md)
- [Elias gamma code](elias-gamma-code.md)
- [The Elias gamma code is prefix-free](elias-gamma-code-is-prefix-free.md)
- [Length of an Elias gamma codeword](length-of-an-elias-gamma-codeword.md)
- [Golomb code](golomb-code.md)
- [The Golomb code is prefix-free](golomb-code-is-prefix-free.md)
- [Optimality of Golomb codes for geometric distributions](optimality-of-golomb-codes-for-geometric-distributions.md)
- [Gap coding with prefix codes is lossless](gap-coding-with-prefix-codes-is-lossless.md)
