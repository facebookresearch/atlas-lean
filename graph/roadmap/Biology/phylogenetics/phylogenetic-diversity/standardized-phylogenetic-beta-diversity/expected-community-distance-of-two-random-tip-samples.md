# Expected community distance of two random tip samples

Let $T$ be a finite rooted tree with real edge weights, positive on its edges, and let $S$ be its set of $s$ [tips](tips.md), the vertices with no children when $T$ is oriented away from its root (the root is a tip when $T$ has one vertex). Let $\mathrm{cost}(u,v)$ be the total weight of the edges on the path between $u$ and $v$, with $\mathrm{cost}(u,u) = 0$; it is symmetric, so the total path cost $\mathrm{TC}(T) = \sum_{\{u,v\}\subseteq S}\mathrm{cost}(u,v)$, the sum of the path [costs](cost.md) over the unordered pairs of distinct tips, is well defined. Let $1 \le a, b \le s$, and let $A$ and $B$ be independent and uniformly distributed on the $a$-element and on the $b$-element subsets of $S$. Then the [community distance](community-distance.md) $\mathrm{CD}(T,A,B)=(ab)^{-1}\sum_{u\in A}\sum_{v\in B}\mathrm{cost}(u,v)$ has expectation, that is, average over all pairs of an $a$-element set $A$ and a $b$-element set $B$ of tips,

$$\mathbb{E}\,\mathrm{CD}(T,A,B) = \frac{2}{s^2}\,\mathrm{TC}(T),$$

whatever the sample sizes $a$ and $b$.

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167, Theorem 1 (p. 4) and its proof (p. 5), with the total path cost (p. 4). The symmetry of the path cost and the probability $a/s$ that a uniform $a$-element sample of the tips contains a given tip are derived here. <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
