# Mean average precision over a test collection

Let $T$ be a finite nonempty set of topics in a test collection with finite document set $D$. For each $t\in T$, let $L_t$ be a possibly empty ranked list of distinct documents from $D$ and $R_t$ the set judged relevant to $t$. Unjudged documents count as nonrelevant and keep their positions in the list.

**Mean average precision** is the arithmetic mean of the individual topic scores:

$$
\operatorname{MAP}=\frac{1}{|T|}\sum_{t\in T}\operatorname{AP}(R_t;L_t).
$$

Each topic has the same weight. Under the zero convention for average precision adopted here, a topic with no relevant documents contributes zero and stays in the denominator.

## Depends on

- [Test collection](../test-collection/test-collection.md)
- [Judged-relevant predicate](../test-collection/relevant.md)
- [Unjudged documents are not judged relevant](../test-collection/not-relevant-of-unjudged.md)
- [Average precision for one information need](average-precision.md)

## Proof depends on

None.

## Related topics

- [Pooling relevance judgments for a test collection](pooling-relevance-judgments.md) describes one way to select topic-document pairs for assessment.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008), online edition (2009), §8.4, equation (8.8), p. 160 (not read; unverified).
