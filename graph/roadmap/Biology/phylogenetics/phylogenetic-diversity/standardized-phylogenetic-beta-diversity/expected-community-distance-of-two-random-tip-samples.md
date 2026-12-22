# Expected community distance of two random tip samples

Let $T$ be a finite rooted tree with positive edge weights and tip set $S$, $|S| = s$, and let $\mathrm{TC}(T) = \sum_{\{u,v\}\subseteq S}\mathrm{cost}(u,v)$ be the sum of the path costs over the unordered pairs of distinct tips. Let $1 \le a, b \le s$, and let $A$ and $B$ be independent and uniformly distributed on the $a$-element and on the $b$-element subsets of $S$. Then the [community distance](community-distance.md) has expectation

$$\mathbb{E}\,\mathrm{CD}(T,A,B) = \frac{2}{s^2}\,\mathrm{TC}(T),$$

whatever the sample sizes $a$ and $b$.

## Depends on

- [Community distance](community-distance.md)

## Proof depends on

- [Community distance](community-distance.md), for the sum of sampled path costs.
- [Marked items in a uniform random sample](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md), for the probability $a/s$ that a uniform $a$-element sample contains a given tip.

## Expansion

Write $\mathrm{CD} = \frac{1}{ab}\sum_{\{u,v\}}\mathrm{cost}(u,v)\,[\mathbf 1_{u\in A}\mathbf 1_{v\in B} + \mathbf 1_{v\in A}\mathbf 1_{u\in B}]$, the terms with $u = v$ vanishing. By independence each product of indicators has expectation $(a/s)(b/s)$, which gives the formula.

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167, Theorem 1 (p. 4). <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
