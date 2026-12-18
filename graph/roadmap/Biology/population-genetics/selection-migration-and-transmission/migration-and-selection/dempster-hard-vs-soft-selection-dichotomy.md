# Dempster's hard vs. soft selection polymorphism dichotomy

This node covers E. R. Dempster's comparison (1955) of two ways in which a population subdivided into $K$ ecological niches can return its adults to a common, randomly mating pool. A biallelic locus has genotype fitnesses $(w_{11,k}, 1, w_{22,k})$, all positive, in niche $k$, and the zygotes formed in the pool are distributed to the niches in proportions $c_k > 0$, $\sum_k c_k = 1$. Under *soft selection* (Levene's model) niche $k$ contributes the fixed fraction $c_k$ of the next pool after selection; its protection conditions are those of [Protected polymorphism in the Levene model](protected-polymorphism-in-the-levene-model.md), where $A_1$ increases when rare if $\sum_k c_k / w_{22,k} > 1$. Under *hard selection* niche $k$ contributes in proportion to $c_k \bar w_k$, its share of the zygotes times their mean fitness there. Then:

1. (Reduction) Hard selection is single-population viability selection with the arithmetic-mean fitnesses $\bar w_{ij} = \sum_k c_k w_{ij,k}$ (and $\bar w_{12} = 1$): the frequency $p$ of $A_1$ in the pool obeys

    $$
    p' = \frac{p\,(\bar w_{11}\, p + 1 - p)}{\bar w_{11}\, p^2 + 2p(1 - p) + \bar w_{22}\, (1 - p)^2}.
    $$

2. (Protection under hard selection) $A_1$ is protected if $\sum_k c_k w_{22,k} < 1$ and lost when rare if $\sum_k c_k w_{22,k} > 1$; symmetrically for $A_2$ with $w_{11,k}$.
3. (Comparison) By the arithmetic–harmonic mean inequality, $\sum_k c_k w_{22,k} < 1$ implies $\sum_k c_k / w_{22,k} > 1$, so protection under hard selection implies protection under soft selection. The converse fails on an open set: there are two-niche fitnesses, and all fitnesses near them, for which both alleles are protected under soft selection while under hard selection $A_1$ goes to fixation from every initial frequency in $(0, 1)$.

Dempster did not use the names "hard" and "soft" selection, which are B. Wallace's later terms; the comparison of protection conditions in those terms is stated in Christiansen (1975).

## Depends on

- [Protected polymorphism in the Levene model](protected-polymorphism-in-the-levene-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The $K$-niche hard-selection recursion, in which niche contributions are proportional to niche mean fitness, with random mating in a common pool.
2. Proof that hard selection reduces identically to a single panmictic population with arithmetic-mean genotype fitnesses $\bar{w}_{ij} = \sum_k c_k w_{ij,k}$, and its boundary protection conditions.
3. Proof that hard-selection protection implies soft-selection protection via the arithmetic–harmonic mean inequality, together with explicit separating two-niche examples.

## Sources

- E. R. Dempster, "Maintenance of genetic heterogeneity", *Cold Spring Harbor Symposia on Quantitative Biology* 20 (1955), 25–32.
- F. B. Christiansen, "Hard and soft selection in a subdivided population", *The American Naturalist* 109 (1975), 11–16.
