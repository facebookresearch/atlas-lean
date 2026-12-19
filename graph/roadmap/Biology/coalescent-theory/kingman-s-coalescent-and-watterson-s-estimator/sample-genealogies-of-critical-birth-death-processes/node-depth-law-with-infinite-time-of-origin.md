# Node depths with an infinite time of origin

Fix $p>0$ and an integer $n\ge1$. Use the [fixed-origin sampling law](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md) $P^t_n$, with any fixed $N>p$, and let the time of origin $t$ tend to infinity. The weak limit of the probability laws on the ordered real depth vector is denoted $P^{(\infty)}_n$.

The fixed-origin depth laws converge weakly to $P^{(\infty)}_n$.

**Proposition 2.4 (preprint).** Under $P^{(\infty)}_n$, the $n-1$ consecutive depths $H_1,\ldots,H_{n-1}$ are independent and identically distributed with density

$$x\longmapsto \frac{p}{(1+px)^2}\,\mathbf 1_{(0,\infty)}(x).$$

## Sources

- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>. The numbering used here is that of this preprint. The source introduces $P^{(\infty)}_n$ as the law with infinite time of origin and recalls it, just before Proposition 2.4, as the limit of $P^t_n$ as $t\to\infty$, without naming a mode of convergence; the statement reads that limit as weak convergence. Proposition 2.4 states the independence and the density of the depths.
- Published article: C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
