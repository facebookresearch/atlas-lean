# Supplier choice probabilities with Gumbel productivity shocks

Let industry $i$ of an [economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md) have a [Cobb–Douglas technology with Hicks-neutral productivity](../endogenous-production-networks/cobb-douglas-technology-with-hicks-neutral-productivity.md) with exponents $\alpha_{ij}$. Suppose its log productivities satisfy *Assumption 4′*:

$$\log A_i(S) = \sum_{j \in S} b_j + \varepsilon_i(S) \qquad (S \subseteq N),$$

where the $b_j$ are constants and the $\varepsilon_i(S)$, $S \subseteq N$, are independent, each Gumbel with scale $\sigma > 0$. Fix a price vector $P \in \mathbb{R}^n_{>0}$ that does not depend on the draws, and write

$$c_{ij} = e^{b_j/\sigma} P_j^{-\alpha_{ij}/\sigma}.$$

**Theorem.**

1. Almost surely, industry $i$ has a unique cost-minimizing supplier set $S_i = \arg\min_S K_i(S, A_i(S), P)$. For every $S \subseteq N$,

    $$\Pr(S_i = S) = \frac{\prod_{j \in S} c_{ij}}{Z_i}, \qquad Z_i = \sum_{S' \subseteq N} \prod_{j \in S'} c_{ij} = \prod_{j \in N} (1 + c_{ij}).$$

2. For every $j \in N$,

    $$\Pr(j \in S_i) = \frac{c_{ij}}{1 + c_{ij}},$$

    and the events $\{j \in S_i\}$, $j \in N$, are independent.

**Proof.** By the [unit cost of a Cobb–Douglas technology](../endogenous-production-networks/unit-cost-of-a-cobb-douglas-technology.md), with $p_j = \log P_j$,

$$-\log K_i(S, A_i(S), P) = \sum_{j \in S} (b_j - \alpha_{ij} p_j) + \varepsilon_i(S).$$

Minimizing the unit cost over the finite set of supplier sets is therefore maximizing $v_S + \varepsilon_i(S)$, with $v_S = \sum_{j \in S}(b_j - \alpha_{ij} p_j)$. By [logit choice probabilities from Gumbel shocks](logit-choice-probabilities-from-gumbel-shocks.md), the maximizer is almost surely unique, and

$$\Pr(S_i = S) = \frac{e^{v_S/\sigma}}{\sum_{S'} e^{v_{S'}/\sigma}}.$$

Here $e^{v_S/\sigma} = \prod_{j \in S} c_{ij}$, and expanding the product gives $\sum_{S'} \prod_{j \in S'} c_{ij} = \prod_{j \in N}(1 + c_{ij})$. This proves part 1.

For part 2, part 1 can be rewritten as

$$\Pr(S_i = S) = \prod_{j \in S} \frac{c_{ij}}{1 + c_{ij}} \prod_{j \notin S} \frac{1}{1 + c_{ij}}.$$

This is the law of independent indicators $\mathbf 1\{j \in S_i\}$ with success probabilities $c_{ij}/(1 + c_{ij})$. ∎

The source states these probabilities conditional on the equilibrium price vector. Here the prices are fixed and independent of the draws.

## Depends on

- [Gumbel CDF](../../../../Probability/distributions/continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)
- [Economy with endogenous choice of suppliers](../endogenous-production-networks/economy-with-endogenous-choice-of-suppliers.md)
- [Cobb–Douglas technology with Hicks-neutral productivity](../endogenous-production-networks/cobb-douglas-technology-with-hicks-neutral-productivity.md)

## Proof depends on

- [Unit cost of a Cobb–Douglas technology](../endogenous-production-networks/unit-cost-of-a-cobb-douglas-technology.md)
- [Logit choice probabilities from Gumbel shocks](logit-choice-probabilities-from-gumbel-shocks.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 6.1, Assumption 4′ and Lemma 4, p. 61, and its proof in Appendix A, p. 79.
