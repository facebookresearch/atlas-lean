# Expected number of crossings among the first r segments

Let $n \ge 2$ and let $S$ be a set of $n$ labelled segments with a set of $K$ pairwise crossings, that is, $K$ unordered pairs of distinct segments; the identity below uses only this set of pairs. Insert the segments in the order of a [uniformly random rearrangement](../../randomized-algorithms/average-case-running-time/uniform-permutation.md) of their labels, and for $r \le n$ let $k_r$ be the number of crossings among the first $r$ segments inserted. For $r < 2$ there are none, $\mathbb{E}[k_r] = 0$. For $2 \le r \le n$,

$$\mathbb{E}[k_r] = K\,\frac{\binom{n-2}{r-2}}{\binom{n}{r}} = K\,\frac{r(r-1)}{n(n-1)},$$

since each crossing pair is among the first $r$ segments with probability $\binom{n-2}{r-2}/\binom{n}{r}$.

## Sources

- *Computational Geometry*, lecture notes, ETH Zürich, autumn 2013, Chapter 10 (Trapezoidal maps), <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2010.pdf>: Lemma 10.12
