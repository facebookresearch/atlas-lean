# Shape of the BM25 term weight

Let $k_1 > 0$ and $0 \le b \le 1$, let $dl \ge 0$ be the length of a document and $avdl > 0$ the average document length, with $B = (1 - b) + b\, dl/avdl > 0$, and let $w > 0$ be a term weight, such as the Robertson–Spärck Jones weight. For a term frequency $tf \ge 0$ put $tf' = tf/B$. The BM25 term weight with the factor $k_1 + 1$ is

$$
w^{BM25}(tf) = \frac{(k_1 + 1)\, tf'}{k_1 + tf'}\, w = \frac{(k_1 + 1)\, tf}{k_1 B + tf}\, w .
$$

Then $0 \le w^{BM25}(tf) < (k_1 + 1)\, w$ for every $tf \ge 0$, and $w^{BM25}(tf) \to (k_1 + 1)\, w$ as $tf \to \infty$.

## Remarks

In the source (Robertson and Zaragoza), the BM25 weight is (3.15), $w_i^{BM25}(tf) = \frac{tf}{k_1((1 - b) + b\, dl/avdl) + tf}\, w_i^{RSJ}$, built from the saturation function $tf/(k + tf)$ for some $k > 0$ (3.10) and the length normalization $B = (1 - b) + b\, dl/avdl$ with $0 \le b \le 1$ (3.12), applied as $tf' = tf/B$ (3.13); "A common variant is to add a $(k_1 + 1)$ component to the numerator of the saturation function", which does not change the ranking (Section 3.5.1). The weight above is that variant. The saturation function satisfies the properties of Section 3.4.2: it is $0$ at $tf = 0$, increases monotonically with $tf$ and asymptotically approaches a maximum as $tf \to \infty$, so that a term's contribution "cannot exceed a saturation point (the asymptotic limit)". The condition $B > 0$, which excludes only $b = 1$ with $dl = 0$, is implicit in the division by $B$ in (3.13).

The Robertson–Spärck Jones weight is negative for a term that occurs in more than half of the documents (Manning, Raghavan and Schütze, Section 11.4.3, after Equation (85) of the online edition; [Negative RSJ boundary](rsj-neg-iff.md)), so the statement asks for $w > 0$.

## Expansion

Statement prerequisites:

- [BM25 term score](../bm25-term-scoring/bm25-term-score.md)
- [BM25 length-normalization factor](../bm25-term-scoring/bm25-length-norm.md)

## Sources

- S. Robertson and H. Zaragoza, *The probabilistic relevance framework: BM25 and beyond*, Foundations and
  Trends in Information Retrieval 3(4), 2009, Section 3.4.2 (saturation), Section 3.4.4, Equation (3.10), Section 3.4.5, Equations (3.12)–(3.15), and Section 3.5.1 (the $(k_1 + 1)$ variant). <https://dmice.ohsu.edu/bedricks/courses/cs635/pdf/robertson_zaragoza_2009.pdf>
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, Section 11.4.3 (Okapi BM25: a non-binary model), the remark after Equation (85) of the online edition that the alternative idf gives a negative term weight for a term in over half the documents. <https://nlp.stanford.edu/IR-book/html/htmledition/okapi-bm25-a-non-binary-model-1.html>
