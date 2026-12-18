# Ranked retrieval

In the binary independence model, each term occurs in a relevant document with probability $p_t$ and in a nonrelevant one with probability $u_t$, independently of the other terms given relevance and given nonrelevance. With interior probabilities and prior, and every term outside the query having $p_t = u_t$, ranking documents by their posterior probability of relevance agrees, ties included, with ranking by the retrieval status value $\sum_{t \in q \cap d} \log \frac{p_t (1 - u_t)}{u_t (1 - p_t)}$. The half-smoothed Robertson–Spärck Jones weight $\log \frac{N - n + 1/2}{n + 1/2}$ of a term in $n$ of $N$ documents is that coefficient for $p_t = 1/2$ and $u_t = (n + 1/2)/(N + 1)$, and it is negative exactly when the term occurs in more than half of the documents. The BM25 term score of [BM25 term scoring](bm25-term-scoring/README.md), with a nonnegative coefficient, a positive saturation parameter and a positive length-normalization factor, is concave in the term frequency over $tf \ge 0$; with moreover $tf \ge 0$, $b \ge 0$ and a positive average document length, it does not increase with the document length, the length-normalization factor being positive at the shorter length; as the saturation parameter tends to $0$ it tends to the coefficient at every positive term frequency, so a summed BM25 score tends to the retrieval status value. The pages below state these results, with the conventions they fix: the natural logarithm and the half-smoothed weight. The strict bound of a BM25 term weight by $(k_1 + 1)$ times a positive weight, and its limit as the term frequency grows, are on a page of their own.

- [Distances between rankings: Kendall tau and Spearman footrule](distances-between-rankings-kendall-tau-and-spearman-footrule.md)
- [Average precision](average-precision.md)
- [Mean average precision](mean-average-precision.md)
- [Robertson–Spärck Jones weight of a term in every document](sign-of-the-robertson-sparck-jones-idf.md)
- [Shape of the BM25 term weight](shape-of-the-bm25-term-weight.md)

- [Google matrix](google-matrix.md)
- [PageRank existence, uniqueness and power-iteration rate](pagerank-existence-uniqueness-and-power-iteration-rate.md)

## Test collections

A [test collection](../../not-yet-classified/test-collection/test-collection.md) pairs a document set and a set of information needs (topics) with binary relevance judgments for some or all topic-document pairs. One way to choose what to judge is to pool the top results of several systems for each topic. Under the [judged-relevant predicate](../../not-yet-classified/test-collection/relevant.md), only a positive judgment puts a document in the topic's relevant set. In particular, [unjudged documents count as nonrelevant](../../not-yet-classified/test-collection/not-relevant-of-unjudged.md).

## Subtopics

The topics below treat term scoring by BM25, the precision, recall and discounted cumulative gain of a ranking at a cutoff, and the probability ranking principle for expected precision.

- [BM25 term scoring](bm25-term-scoring/README.md)
- [Discounted cumulative gain at a cutoff](discounted-cumulative-gain-at-a-cutoff/README.md)
- [Precision at a cutoff](precision-at-a-cutoff/README.md)
- [Recall at a cutoff](recall-at-a-cutoff/README.md)

## The binary independence model and the Robertson-Spärck Jones weight

- [Bim Weight](bim-weight.md)
- [Binary Independence Model](binary-independence-model.md)
- [Coeff](coeff.md)
- [Rel Lik](rel-lik.md)
- [Nonrel Lik](nonrel-lik.md)
- [Odds](odds.md)
- [Posterior](posterior.md)
- [Odds Const](odds-const.md)
- [Rsv](rsv.md)
- [Odds Const pos](odds-const-pos.md)
- [Rel Lik pos](rel-lik-pos.md)
- [Nonrel Lik pos](nonrel-lik-pos.md)
- [BIM log-odds identity](log-odds-eq.md)
- [BIM rank equivalence, ties included](ranked-at-least-posterior-eq.md)
- [Rsj](rsj.md)
- [Negative RSJ boundary](rsj-neg-iff.md)
- [Zero RSJ boundary](rsj-eq-zero-iff.md)
- [RSJ weight as a BIM coefficient](rsj-eq-bim-weight.md)

## Shape properties of BM25 term scores

- [Concavity in term frequency](bm25-term-score-concave-on.md)
- [Longer documents score no higher](bm25-term-score-le-of-doc-len-le.md)
- [Longer documents score strictly lower when every factor is active](bm25-term-score-lt-of-doc-len-lt.md)
- [Flat in document length](bm25-term-score-doc-len-eq.md)
- [Error identity](bm25-term-score-sub-eq.md)
- [Binary limit of one term, signed coefficient](tendsto-bm25-term-score-nhds-gt-zero.md)
- [Binary limit of a query score](tendsto-sum-bm25-term-score-nhds-gt-zero.md)
- [Binary limit with BIM coefficients](tendsto-sum-bm25-term-score-coeff.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, HTML edition, [§8.1](https://nlp.stanford.edu/IR-book/html/htmledition/information-retrieval-system-evaluation-1.html) (test collections) and [§8.5](https://nlp.stanford.edu/IR-book/html/htmledition/assessing-relevance-1.html) (pooling).
- S. Robertson, [*On the history of evaluation in IR*](https://staff.city.ac.uk/~sbrp622/papers/JIS_history_preprint.pdf), Journal of Information Science 34(4), 2008, author preprint, §§4.1 and 4.1.1, p. 11 (TREC topics and pooling).
- S. Robertson and H. Zaragoza, *The probabilistic relevance framework: BM25 and beyond*, Foundations and
  Trends in Information Retrieval 3(4), 2009, Section 2 (equation (2.5) and the assumption on non-query terms). <https://dmice.ohsu.edu/bedricks/courses/cs635/pdf/robertson_zaragoza_2009.pdf>
- CS 276 Information Retrieval and Web Search, course schedule, Stanford University. <https://web.stanford.edu/class/cs276/course_schedule.html> Background reference.
