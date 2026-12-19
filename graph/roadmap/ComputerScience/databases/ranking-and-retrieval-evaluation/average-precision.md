# Average precision

Fix one information need. Let $D$ be a finite document set and $R \subseteq D$ its set of relevant
documents. For a nonnegative integer $m$, let $r = (r_1,\ldots,r_m)$ list the $m$ distinct documents
retrieved from $D$ in rank order. The list may be empty and need not exhaust $D$.

For each $d \in R$, set $p(d) = 0$ if $d$ is missing from $r$. If $d = r_k$ for $1 \le k \le m$, let
$p(d)$ be precision at $k$: the fraction of the first $k$ entries of $r$ that belong to $R$, including
$d$ in the count.
The average precision of $r$ is

$$
\mathrm{AP}(r,R) =
\begin{cases}
\displaystyle\frac{1}{|R|}\sum_{d\in R}p(d) & R \ne \varnothing,\\
0 & R = \varnothing.
\end{cases}
$$

## Depends on

- [Precision at k](precision-at-a-cutoff/precision-at.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, HTML edition, [§8.3](https://nlp.stanford.edu/IR-book/html/htmledition/evaluation-of-unranked-retrieval-sets-1.html) and [§8.4, (43) and the two paragraphs after it](https://nlp.stanford.edu/IR-book/html/htmledition/evaluation-of-ranked-retrieval-results-1.html) (nonempty $R$, including missed documents).
- Apache Spark, *PySpark 3.5.6 documentation*, 2025, [RankingMetrics.meanAveragePrecision](https://spark.apache.org/docs/3.5.6/api/python/reference/api/pyspark.mllib.evaluation.RankingMetrics.html#pyspark.mllib.evaluation.RankingMetrics.meanAveragePrecision) (convention for empty $R$).
