# Xu's theory of the Beavis effect

When a QTL effect is reported only if its test statistic exceeds a threshold, the estimated proportion of variance explained among reported QTL is biased upward relative to the untruncated estimator, increasingly so as the threshold rises and power falls.

Let a single-QTL test statistic $T$ have the noncentral $\chi^2_1$ law with noncentrality $\lambda=Nh_q^2/(1-h_q^2)$ for a QTL explaining a fraction $h_q^2\in(0,1)$ of variance in a sample of size $N\ge1$, let the variance fraction be estimated by $\hat h^2=T/(N+T)$, and let the estimate be reported only if $T>c$ for a threshold $c>0$ with $\Pr(T\le c)>0$.

**Theorem (Xu, 2003).** Under the hypotheses above

$$
\mathbb{E}\bigl[\hat h^2\mid T>c\bigr]=\frac{\mathbb{E}\bigl[\tfrac{T}{N+T}\,\mathbb{1}\{T>c\}\bigr]}{\Pr(T>c)}>\mathbb{E}\,\hat h^2,
$$

because $T$ given $T>c$ strictly dominates $T$ stochastically and $t\mapsto t/(N+t)$ is strictly increasing; the conditional mean increases with $c$. Inverting it, computed from the truncated noncentral $\chi^2_1$ law, gives Xu's bias-corrected estimate.

## Depends on

None.

## Proof depends on

- [Interval mapping of quantitative trait loci (Lander–Botstein)](../../../quantitative-genetics/informative-trait-selection-for-multitrait-qtl-mapping/lander-botstein-interval-mapping-of-quantitative-trait-loci.md)
- [The Cochran–Armitage trend test is asymptotically χ²₁](../../association-tests/cochran-armitage-trend-test/tendsto-in-distribution-ca-stat.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Noncentral chi-square law of QTL test statistics.
2. Truncation at the detection threshold.
3. Expected estimate, bias and correction.

## Sources

- [S. Xu, *Theoretical basis of the Beavis effect*, Genetics 165 (2003), 2259-2268](https://doi.org/10.1093/genetics/165.4.2259)
