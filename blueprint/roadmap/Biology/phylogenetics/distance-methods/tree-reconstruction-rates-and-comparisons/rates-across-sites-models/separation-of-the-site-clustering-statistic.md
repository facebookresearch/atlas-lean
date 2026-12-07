# Separation of the site clustering statistic

This page compares the conditional means of the site clustering statistic, given the site's rate, at two rates that differ by at least a given amount. The question is how well this mean tells sites with different rates apart.

Let $T$ be a phylogeny with $n$ leaves, edge weights in $[f,g]$ (where $0 < f \le g$) and tree metric $d$, the sum of the edge weights along the path between two leaves. Fix $M > 0$. Call a set $\Upsilon$ of leaf pairs **$\gamma_s$-sparse** if the paths of distinct pairs in $\Upsilon$ are edge-disjoint, $|\Upsilon| \ge \gamma_s n$, and $2f \le d(a,b) \le M$ for every $(a,b) \in \Upsilon$. Fix a $\gamma_s$-sparse $\Upsilon$. For a rate $\lambda \ge 0$ define

$$U_\Upsilon(\lambda) = \frac{1}{|\Upsilon|}\sum_{(a,b)\in\Upsilon} e^{-\lambda d(a,b)},$$

the conditional mean, given that a site's rate is $\lambda$, of the site's centred and scaled fraction of pairs in $\Upsilon$ whose two leaves agree. Let $\lambda, \lambda' \ge 0$ be two rates and $\beta$ a real number.

**Proposition.** If $\lambda - \lambda' \ge \beta \ge 0$, then
$$U_\Upsilon(\lambda') - U_\Upsilon(\lambda) \ge e^{-\lambda M}\big(e^{2f\beta} - 1\big).$$

## Expansion

Each term satisfies $e^{-\lambda' d} - e^{-\lambda d} = e^{-\lambda d}(e^{(\lambda-\lambda')d} - 1) \ge e^{-\lambda M}(e^{2f\beta}-1)$ because $2f \le d \le M$.

## Sources

- Elchanan Mossel, Sebastien Roch, "Identifiability and inference of non-parametric rates-across-sites models on large-scale phylogenies", arXiv (2011). Section 3, Proposition 5 (Separation of $\mathcal U_i$). <https://doi.org/10.48550/arXiv.1108.0129>. Published version: Journal of Mathematical Biology 67(4) (2013), 767–797, <https://doi.org/10.1007/s00285-012-0571-4>; the locator above refers to the arXiv version.
