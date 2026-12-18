# Mean average precision

Let $Q$ be a finite nonempty set of information needs and $D$ a finite set of documents. For each
$q \in Q$, let $R_q \subseteq D$ be the documents relevant to $q$ and $r_q$ the ranked list of distinct
documents retrieved from $D$ for $q$, possibly empty. Write $\mathrm{AP}(r_q,R_q)$ for its average
precision. Mean average precision gives each need the same weight:

$$
\mathrm{MAP} = \frac{1}{|Q|}\sum_{q \in Q}\mathrm{AP}(r_q,R_q).
$$

A need with $R_q = \varnothing$ counts in $|Q|$ and contributes zero to the sum.

## Depends on

- [Average precision](average-precision.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, HTML edition, [§8.4, (43) and the two paragraphs after it](https://nlp.stanford.edu/IR-book/html/htmledition/evaluation-of-ranked-retrieval-results-1.html) (equal weighting of information needs).
- Apache Spark, *PySpark 3.5.6 documentation*, 2025, [RankingMetrics.meanAveragePrecision](https://spark.apache.org/docs/3.5.6/api/python/reference/api/pyspark.mllib.evaluation.RankingMetrics.html#pyspark.mllib.evaluation.RankingMetrics.meanAveragePrecision) (inclusion of needs with no relevant documents).
