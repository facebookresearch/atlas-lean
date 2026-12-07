# Ranked retrieval

In the binary independence model, each term occurs in a relevant document with probability $p_t$ and in a nonrelevant one with probability $u_t$, independently of the other terms given relevance and given nonrelevance. With interior probabilities and prior, and every term outside the query having $p_t = u_t$, ranking documents by their posterior probability of relevance agrees, ties included, with ranking by the retrieval status value $\sum_{t \in q \cap d} \log \frac{p_t (1 - u_t)}{u_t (1 - p_t)}$. The half-smoothed Robertson–Spärck Jones weight $\log \frac{N - n + 1/2}{n + 1/2}$ of a term in $n$ of $N$ documents is that coefficient for $p_t = 1/2$ and $u_t = (n + 1/2)/(N + 1)$, and it is negative exactly when the term occurs in more than half of the documents. The BM25 term score of [BM25 term scoring](bm25-term-scoring/README.md), with a nonnegative coefficient, a positive saturation parameter and a positive length-normalization factor, is concave in the term frequency over $tf \ge 0$; with moreover $tf \ge 0$, $b \ge 0$ and a positive average document length, it does not increase with the document length, the length-normalization factor being positive at the shorter length; as the saturation parameter tends to $0$ it tends to the coefficient at every positive term frequency, so a summed BM25 score tends to the retrieval status value. The pages below state these results, with the conventions they fix: the natural logarithm and the half-smoothed weight. The strict bound of a BM25 term weight by $(k_1 + 1)$ times a positive weight, and its limit as the term frequency grows, are on a page of their own.

- [Part 1 of 2](part-01/README.md)
- [Part 2 of 2](part-02/README.md)
- [BM25 term scoring](bm25-term-scoring/README.md)
- [Discounted cumulative gain at a cutoff](discounted-cumulative-gain-at-a-cutoff/README.md)
- [Precision at a cutoff](precision-at-a-cutoff/README.md)
- [Recall at a cutoff](recall-at-a-cutoff/README.md)
