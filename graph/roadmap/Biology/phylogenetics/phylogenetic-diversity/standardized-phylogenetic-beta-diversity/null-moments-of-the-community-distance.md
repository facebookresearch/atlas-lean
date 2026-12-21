# Variance of the community distance of two random tip samples

Let $T$ be a finite rooted tree with positive edge weights $w_e$ and tip set $S$, $|S| = s \ge 2$. Let $\mathrm{TC}(T)$ be the sum of the path costs over the unordered pairs of distinct tips, $\mathrm{TC}(e)$ the sum of the path costs over pairs whose path contains edge $e$, and $\mathrm{TC}(u) = \sum_{v \in S}\mathrm{cost}(u,v)$ for a tip $u$. Let $1 \le a, b \le s$, and let $A$ and $B$ be independent and uniformly distributed on the $a$-element and on the $b$-element subsets of $S$. Then the [community distance](community-distance.md) satisfies

$$\operatorname{Var}\mathrm{CD}(T,A,B) = k_1\,\mathrm{TC}(T)^2 + (k_2 - k_1)\sum_{u\in S}\mathrm{TC}(u)^2 + (k_1 - 2k_2 + k_3)\sum_{e} w_e\,\mathrm{TC}(e) - \bigl(\mathbb{E}\,\mathrm{CD}(T,A,B)\bigr)^2$$

with

$$k_1 = \frac{4(a-1)(b-1)}{ab\,s^2(s-1)^2}, \quad k_2 = \frac{2(a-1)(b-1)}{ab\,s^2(s-1)^2} + \frac{(a-1)+(b-1)}{ab\,s^2(s-1)}, \quad k_3 = \frac{2(a-1)(b-1)}{ab\,s^2(s-1)^2} + \frac{2}{ab\,s^2},$$

where the mean $\mathbb{E}\,\mathrm{CD}(T,A,B)$ is the [expected community distance](expected-community-distance-of-two-random-tip-samples.md).

## Depends on

- [Community distance](community-distance.md)
- [Expected community distance of two random tip samples](expected-community-distance-of-two-random-tip-samples.md)

## Proof depends on

- [Community distance](community-distance.md), for the sampled sum of path costs.
- [Expected community distance](expected-community-distance-of-two-random-tip-samples.md), for the squared mean subtracted from the second moment.
- [Marked items in a uniform random sample](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md), for the probabilities $a/s$ and $a(a-1)/(s(s-1))$ that a uniform $a$-element sample contains one given tip or two given tips.

## Expansion

The second moment $\mathbb{E}[\mathrm{CD}^2]$ is a double sum over pairs of tip-to-tip paths. Grouping the pairs by whether the two paths share zero, one or two endpoints yields the three tree statistics, and $\sum_{\{u,v\}}\mathrm{cost}(u,v)^2 = \sum_e w_e\,\mathrm{TC}(e)$ because each path cost is a sum of its edge weights. Check: for $s = 2$ and $a = b = 1$ the formula gives variance $c^2/4$ for the single path cost $c$, matching direct enumeration. Each tree statistic takes a constant number of traversals, in time linear in the number of nodes of $T$.

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167: Theorem 2 (p. 5), which states the standard deviation, the square root of this expression, with its proof in Eqs. (2)–(7) (pp. 5–7); "Computing the standard deviation of the CD" (p. 11) for the traversals. <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
