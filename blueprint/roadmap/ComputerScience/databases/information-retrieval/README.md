# Information retrieval

In the vector space model, documents and queries are vectors of term weights indexed by the vocabulary of a corpus. For a corpus of $N$ documents, the tf-idf weight of a term $t$ in a document $d$ is $\mathrm{tf}(t, d) \cdot \mathrm{idf}(t)$, where $\mathrm{tf}(t, d)$ counts the occurrences of $t$ in $d$, $\mathrm{df}(t)$ counts the documents that contain $t$, and $\mathrm{idf}(t) = \log(N / \mathrm{df}(t))$; documents are ranked for a query by the cosine similarity of their tf-idf vectors to the query's, the inner product divided by the product of the norms. The cosine of two vectors with nonnegative weights lies in $[0, 1]$, and the ranking it induces does not change under positive scaling of either vector or under a strictly increasing transform of the score; a term that occurs in every document has $\mathrm{idf} = 0$. The pages below state these definitions and facts, with the conventions they fix: the natural logarithm, $\mathrm{idf}(t) = 0$ for a term in no document, and cosine $0$ for a zero vector. Variants such as sublinear tf are not stated here.

## Statistics

- [Tf](tf.md)
- [Df](df.md)
- [Idf](idf.md)
- [Tf Idf](tf-idf.md)
- [Query Tf Idf](query-tf-idf.md)
- [Vocab](vocab.md)
- [Mem vocab](mem-vocab.md)
- [Tf pos iff](tf-pos-iff.md)
- [Df le](df-le.md)
- [Df eq iff forall mem](df-eq-iff-forall-mem.md)
- [Idf nonneg](idf-nonneg.md)
- [Idf eq zero iff](idf-eq-zero-iff.md)
- [Idf eq zero of forall mem](idf-eq-zero-of-forall-mem.md)
- [Idf pos](idf-pos.md)
- [Idf lt idf of df lt](idf-lt-idf-of-df-lt.md)
- [Tf Idf nonneg](tf-idf-nonneg.md)
- [Tf Idf eq zero of not mem](tf-idf-eq-zero-of-not-mem.md)
- [Query Tf Idf nonneg](query-tf-idf-nonneg.md)
- [Query Tf Idf eq zero of df eq zero](query-tf-idf-eq-zero-of-df-eq-zero.md)
- [Tf to Corpus](tf-to-corpus.md)
- [Df to Corpus](df-to-corpus.md)

## Vector Space

- [Dot On](dot-on.md)
- [Norm On](norm-on.md)
- [Cosine Sim](cosine-sim.md)
- [Norm On nonneg](norm-on-nonneg.md)
- [Cosine Sim comm](cosine-sim-comm.md)
- [Cosine Sim zero left](cosine-sim-zero-left.md)
- [Cosine Sim self](cosine-sim-self.md)
- [Cosine Sim le one](cosine-sim-le-one.md)
- [Cosine Sim nonneg](cosine-sim-nonneg.md)
- [Cosine Sim mem Icc](cosine-sim-mem-icc.md)
- [Cosine Sim smul left](cosine-sim-smul-left.md)
- [Cosine Sim smul right](cosine-sim-smul-right.md)

## Ranking

- [Ranked At Least](ranked-at-least.md)
- [Ranked At Least comp of strict Mono](ranked-at-least-comp-of-strict-mono.md)
- [Ranked At Least cosine Sim smul query](ranked-at-least-cosine-sim-smul-query.md)
- [Ranked At Least cosine Sim smul docs](ranked-at-least-cosine-sim-smul-docs.md)
- [Cosine Score](cosine-score.md)
- [Cosine Score mem Icc](cosine-score-mem-icc.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008 (online edition, 2009), Section 6.2.1, Eq. (6.7) (inverse document frequency), Section 6.2.2, Eq. (6.8) (tf-idf weight), and Section 6.3.1, Eq. (6.10) (cosine similarity). <https://nlp.stanford.edu/IR-book/pdf/06vect.pdf>
