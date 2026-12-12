# Svensson's theorem on generation times and serial intervals

The serial interval between symptom onsets in an infector–infectee pair equals the generation time plus the difference of the two incubation periods; with independent identically distributed incubation periods it has the same mean as the generation time and a variance at least as large.

Let an infector be infected at time $0$ with incubation period $X_1\ge 0$, and let it infect an infectee at time $G\ge 0$ (the generation time), the infectee having incubation period $X_2\ge 0$. Assume $X_1$ and $X_2$ are identically distributed with finite variance $\sigma_X^2$, $X_2$ is independent of $(X_1,G)$, $X_1$ is independent of $G$, and $G$ has finite mean and variance.

**Theorem (Svensson, 2007).** Under the hypotheses above, the serial interval $W=G+X_2-X_1$ satisfies

$$
\mathbb{E}W=\mathbb{E}G,\qquad\operatorname{Var}W=\operatorname{Var}G+2\sigma_X^2 ,
$$

with equality of variances exactly when the incubation period is almost surely constant; when infectiousness depends on the infector's incubation period (so $X_1$ and $G$ are dependent) the variance acquires the covariance term $-2\operatorname{Cov}(G,X_1)$ while the means still agree.

## Depends on

None.

## Proof depends on

- [Variance of a sum of uncorrelated variables with equal variance](../../../../Probability/moments/variance-sum-eq-card-mul-of-uncorrelated.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Individual-level model of infection, incubation and transmission times.
2. Decomposition of the serial interval and computation of its mean and variance.
3. Effect of dependence between infectiousness and incubation.

## Sources

- [Å. Svensson, *A note on generation times in epidemic models*, Mathematical Biosciences 208 (2007), 300-311](https://doi.org/10.1016/j.mbs.2006.10.010)
