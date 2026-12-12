# Dempster's hard vs. soft selection polymorphism dichotomy

This node covers E. R. Dempster's theorem (1955) contrasting *soft selection* (Levene's model, where each ecological niche contributes a fixed proportion $c_k$ of adults after local selection) with *hard selection* (where each niche's contribution to the global mating pool is proportional to its mean local fitness $\bar{w}_k$). For a biallelic locus in $K$ niches with relative genotype fitnesses $(w_{11,k}, 1, w_{22,k})$ and niche weights $c_k > 0$ ($\sum_k c_k = 1$), protection of allele $A_1$ under soft selection requires the weighted harmonic mean of $w_{22,k}$ to be less than $1$:

$$
\sum_{k=1}^K \frac{c_k}{w_{22,k}} > 1,
$$

whereas under hard selection the global recurrence reduces to single-niche selection with arithmetic-mean fitnesses $\bar{w}_{ij} = \sum_k c_k w_{ij,k}$, so protection requires $\sum_k c_k w_{22,k} < 1$. By the Cauchy–Schwarz (AM–HM) inequality, hard-selection protection strictly implies soft-selection protection, while an open region of fitness parameters maintains polymorphism under soft selection yet leads to fixation under hard selection.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formal definitions of the $K$-niche soft-selection (Levene) and hard-selection (Dempster) diploid recursions with random mating across niches.
2. Proof that hard selection reduces identically to a single panmictic population with arithmetic-mean genotype fitnesses $\bar{w}_{ij} = \sum_k c_k w_{ij,k}$.
3. Proof of the strict inclusion of hard-selection protection conditions inside soft-selection protection conditions via the AM–HM inequality, together with explicit separating witnesses.

## Sources

- E. R. Dempster, "Maintenance of genetic heterogeneity", *Cold Spring Harbor Symposia on Quantitative Biology* 20 (1955), 25–32.
- F. B. Christiansen, "Hard and soft selection in a subdivided population", *The American Naturalist* 109 (1975), 11–16.
