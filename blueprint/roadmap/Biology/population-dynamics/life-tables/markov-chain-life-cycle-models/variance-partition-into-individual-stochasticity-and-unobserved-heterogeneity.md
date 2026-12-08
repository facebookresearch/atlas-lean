# Variance partition into individual stochasticity and unobserved heterogeneity

**Setting.** Let $G$ (heterogeneity groups) and $S$ (living stages) be finite sets. A newborn falls in group $k$ with probability $\pi_k$ ($\pi_k \ge 0$, $\sum_k \pi_k = 1$) and keeps that group for life; it starts in stage $j$ with conditional probability $a_{kj}$ ($a_{kj} \ge 0$, $\sum_j a_{kj} = 1$) and then follows the absorbing chain of group $k$, whose transient matrix $U_k$ has nonnegative entries $U_k(i,j)$, the probability of moving from $j$ to $i$, column sums at most $1$, and spectral radius below $1$. A path from stage $j$ is the list $l$ of living stages visited after $j$ before death, with [path weight](path-weight.md) $w_k(j,l)$; the joint weight of a group, an initial stage and a path is $\pi_k\,a_{kj}\,w_k(j,l)$. Let $\xi_k(j,l)$ be a real outcome of the group, the initial stage and the path with finite first and second moments (the families $l \mapsto w_k(j,l)\,\xi_k(j,l)$ and $l \mapsto w_k(j,l)\,\xi_k(j,l)^2$ are summable for all $k$ and $j$). Its group mean and variance are $\mu_k = \sum_j a_{kj}\sum_l w_k(j,l)\,\xi_k(j,l)$ and $v_k = \sum_j a_{kj}\sum_l w_k(j,l)\,(\xi_k(j,l)-\mu_k)^2$, and its cohort mean is $m = \sum_k \pi_k\,\mu_k$.

**Proposition.** The inter-individual variance of $\xi$ in the cohort is

$$\sum_k \pi_k \sum_j a_{kj} \sum_l w_k(j,l)\,\bigl(\xi_k(j,l) - m\bigr)^2 = \underbrace{\sum_k \pi_k\, v_k}_{\text{within-group}} + \underbrace{\sum_k \pi_k\,(\mu_k - m)^2}_{\text{unobserved heterogeneity}},$$

that is, $V(\xi) = \mathbb E_\pi\bigl[V(\xi_k)\bigr] + V_\pi\bigl[\mathbb E(\xi_k)\bigr]$, with $\mathbb E_\pi$ and $V_\pi$ the mean and variance over the mixing distribution. The first, within-group term is the variance among individuals sharing identical stage-specific rates; the second, between-group term is $0$ when all groups of positive mixing probability have the same mean.

## Remarks

**The source's claims beyond the statement above.** Jenouvrier et al. (2018), Section 3.6, on the first term of Eq. (14): "The first term in Equation (14) is the within‐group variance, and is due to individual stochasticity." Jenouvrier et al. (2018), Section 3.6, on the second term of Eq. (14): "In the absence of UH, this component is zero." Jenouvrier et al. (2018), Section 3.6 (Table 3): "About 4% of the variance in age at first reproduction, 6% of the variance in longevity and 22% of the variance in LRO is due to UH."

## Sources

- S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting effects of unobserved heterogeneity and individual stochasticity in the life history of the southern fulmar", *Journal of Animal Ecology* (2018), Eqs. (11)–(12) and (14) and Table 3. <https://doi.org/10.1111/1365-2656.12752> (PMC5765524)
