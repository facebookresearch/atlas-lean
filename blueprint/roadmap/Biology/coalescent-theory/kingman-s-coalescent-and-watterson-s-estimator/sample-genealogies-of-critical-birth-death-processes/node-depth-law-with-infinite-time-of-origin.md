# Node depths with an infinite time of origin

Fix $p>0$ and an integer $n\ge1$. Use the [fixed-origin sampling law](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md) $P^t_n$, with any fixed $N>p$, and let the time of origin $t$ tend to infinity. The weak limit of the probability laws on the ordered real depth vector is denoted $P^{(\infty)}_n$.

**Proposition 2.4 (preprint).** The fixed-origin depth laws converge weakly to $P^{(\infty)}_n$. Under $P^{(\infty)}_n$, the $n-1$ consecutive depths $H_1,\ldots,H_{n-1}$ are independent and identically distributed with density

$$x\longmapsto \frac{p}{(1+px)^2}\,\mathbf 1_{(0,\infty)}(x).$$

For $n=1$ the vector is empty. A density value at the single endpoint $0$ does not change the law.

## Depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)

## Proof depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)

## Expansion

Take the limit of the fixed-origin joint distribution at fixed $n$ and $p$. Its independent coordinates have distribution function $px/(1+px)$ for $x\ge0$.

## Sources

- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>. The numbering used here is that of this preprint.
- Published article: C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
