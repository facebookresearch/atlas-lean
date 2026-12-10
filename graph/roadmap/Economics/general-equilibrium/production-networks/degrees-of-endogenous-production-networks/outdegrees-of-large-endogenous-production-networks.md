# Outdegrees of large endogenous production networks

Consider a sequence of $n$-industry [economies with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md) satisfying:

- every industry has a [Cobb–Douglas technology](../endogenous-production-networks/cobb-douglas-technology-with-hicks-neutral-productivity.md), with exponents from a fixed array $(\alpha_{ij})$, and preferences of the Cobb–Douglas form of Assumption 2′;
- log productivities follow Assumption 4′ of [supplier choice probabilities with Gumbel productivity shocks](supplier-choice-probabilities-with-gumbel-productivity-shocks.md), with constants $b_j$ and independent Gumbel draws;
- the exponents satisfy the source's Assumption 5′: there is $\theta < 1$ with $\sum_j\alpha_{ij} \le \theta$ for every $i$; for every $\epsilon > 0$ there is $T$ with $\sum_{j \ge T}\alpha_{ij} \le \epsilon$ for every $i$; and the average exogenous outdegrees $\bar\alpha_j$ of [indegree and outdegree bounds](indegree-and-outdegree-bounds-in-large-production-networks.md) exist.

Let $O_j(n)$ be the normalized outdegrees of the equilibrium networks.

**Theorem.** Almost surely,

$$\liminf_{n \to \infty} O_j(n) \ge \bar\alpha_j\, \frac{e^{b_j}}{1 + e^{b_j}} \quad \text{for every } j.$$


The source compares the outdegree of $j$ with its expectation given equilibrium prices, using the independent choices of [supplier choice probabilities with Gumbel productivity shocks](supplier-choice-probabilities-with-gumbel-productivity-shocks.md), a Chernoff bound and the Borel–Cantelli lemma. It then bounds the prices through the growth analysis.

## Depends on

- [Economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md)
- [Supplier choice probabilities with Gumbel productivity shocks](supplier-choice-probabilities-with-gumbel-productivity-shocks.md)
- [Indegree and outdegree bounds in large production networks](indegree-and-outdegree-bounds-in-large-production-networks.md)

## Proof depends on

- [Supplier choice probabilities with Gumbel productivity shocks](supplier-choice-probabilities-with-gumbel-productivity-shocks.md)
- [Indegree and outdegree bounds in large production networks](indegree-and-outdegree-bounds-in-large-production-networks.md)

## Proof sketch

A proof must:

- account for the dependence of the equilibrium prices $P(n)$ on the same productivity draws that determine the supplier choices, since [supplier choice probabilities](supplier-choice-probabilities-with-gumbel-productivity-shocks.md) holds for prices fixed independently of the draws. A uniform bound over prices, or a conditioning argument that it justifies, is needed;
- prove the lower bound $P_j(n)^{-\alpha_{ij}} \ge 1$, or the asymptotic version it uses, with the uniformity in $i \le n$ that the average over $i$ requires;
- apply a concentration inequality and the Borel–Cantelli lemma to the weighted sums $\frac{1}{n} \sum_i \alpha_{ij} \mathbf 1\{j \in S_i(n)\}$, with the weights $\alpha_{ij} \le 1$;
- derive the non-constancy of the limit sequences from the bounds and $\sum_j \bar\alpha_j \le 1$.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 6.2, Theorem 10, parts 2 and 3, p. 62, and the proof of part 3 in Appendix A, pp. 80–81.
