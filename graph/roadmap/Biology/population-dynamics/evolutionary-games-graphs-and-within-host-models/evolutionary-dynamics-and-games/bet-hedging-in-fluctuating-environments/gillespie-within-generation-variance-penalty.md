# Gillespie's within-generation variance penalty (bet-hedging) theorem

This node covers J. H. Gillespie's within-generation variance-penalty theorem (1974) and its synthesis as a general evolutionary principle (1977), showing that natural selection in finite populations favors reduced offspring-number variance (bet-hedging) even when environments are constant and mean offspring numbers are equal. Consider a haploid population of constant size $N$ with two alleles $A_1, A_2$ whose individual offspring counts in each generation are independent random variables with means $\mu_1, \mu_2$ and finite variances $\sigma_1^2, \sigma_2^2$. In the large-$N$ diffusion limit with weak differences $\mu_1 - \mu_2 = O(N^{-1})$ and $\sigma_1^2 - \sigma_2^2 = O(1)$, the allele frequency $X_t$ of $A_1$ solves a one-dimensional diffusion on $[0, 1]$ whose drift coefficient is proportional to

$$
\left(\mu_1 - \frac{\sigma_1^2}{N}\right) - \left(\mu_2 - \frac{\sigma_2^2}{N}\right)
$$

(and in the stochastic-environment across-generation limit, selection maximizes $\mu - \sigma^2 / (2\mu)$, the second-order expansion of geometric mean fitness). Consequently, an allele with lower mean offspring number can still enjoy higher fixation probability than a higher-mean competitor if its offspring variance is sufficiently smaller.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Construction of Gillespie's finite-population haploid model with random offspring numbers and exact calculation of the first two conditional moments $\mathbb{E}[\Delta X \mid X]$ and $\operatorname{Var}(\Delta X \mid X)$ to order $O(N^{-1})$.
2. Diffusion scaling limit yielding the effective fitness $\mu_i - \sigma_i^2 / N$ and the explicit Kimura-type fixation probability depending on both $\mu_i$ and $\sigma_i^2$.
3. Comparison with between-generation environmental variance (geometric mean $\mathbb{E}[\log W] \approx \log \mu - \sigma^2/(2\mu^2)$).

## Sources

- J. H. Gillespie, "Natural selection for within-generation variance in offspring number", *Genetics* 76 (1974), 601–606.
- J. H. Gillespie, "Natural selection for variances in offspring numbers: a new evolutionary principle", *The American Naturalist* 111 (1977), 1010–1014.
