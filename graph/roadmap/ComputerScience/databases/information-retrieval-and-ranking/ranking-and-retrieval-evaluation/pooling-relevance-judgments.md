# Pooling relevance judgments for a test collection

Let $D$ be a finite document collection and $T$ a set of topics, each representing an information need. A test collection records a partial binary judgment on $T\times D$: a pair can be judged relevant, judged nonrelevant or left unjudged.

For a finite nonempty family of retrieval systems $S$ and a positive integer depth $b$, let $L_{s,t}$ be the ranked list of documents returned by system $s$ for topic $t$. The **pool** for $t$ is

$$
P_t=\bigcup_{s\in S}\{d:d\text{ occurs among the first }b\text{ entries of }L_{s,t}\}.
$$

A shorter list contributes all its entries. Pooling selects these documents for assessment, counting a document only once per topic. Under the scoring convention here, only a positive judgment makes a document relevant. An unjudged document is scored as nonrelevant but remains distinguishable from one explicitly judged nonrelevant. Pooling does not require this particular scoring convention.

## Depends on

- [Test collection](../test-collection/test-collection.md)
- [Judged-relevant predicate](../test-collection/relevant.md)
- [Unjudged documents are not judged relevant](../test-collection/not-relevant-of-unjudged.md)

## Proof depends on

None.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008), online edition (2009), §8.1, p. 152, and §8.5 (not read; unverified).
- S. Robertson, *On the history of evaluation in IR*, Journal of Information Science 34(4) (2008), author preprint, §4 (not read; unverified).
