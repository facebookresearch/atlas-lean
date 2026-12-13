# Minimax growth rate of a metapopulation epidemic under adversarial migration of infectives

**Setting.** A population is divided into a nonempty finite set of groups. In group $i$ the contact rate is $\beta_i > 0$ and the recovery rate is a real number $\gamma_i$. For a distribution $\pi$ of susceptibles over the groups and a migration rate matrix $Q$ of the infectives, let

$$
A(\pi, Q) = \mathrm{diag}(\beta)\mathrm{diag}(\pi) - \mathrm{diag}(\gamma) + Q
$$

be the [generator of the mean matrix semigroup](../../epidemic-games/minimax-control-of-metapopulation-epidemics/mean-generator.md) of the early epidemic, and let the [growth rate](../../epidemic-games/minimax-control-of-metapopulation-epidemics/growth-rate.md) $\tau(\pi, Q)$ be the largest real part of a complex eigenvalue of $A(\pi, Q)$. Let $\mathcal{S}$ be the [relative interior of the probability simplex](../../epidemic-games/minimax-control-of-metapopulation-epidemics/susceptible-distributions.md) ($\pi_i > 0$ for every $i$ and $\sum_i \pi_i = 1$) and $\mathcal{Q}$ the set of [irreducible rate matrices](../../epidemic-games/minimax-control-of-metapopulation-epidemics/migration-rate-matrices.md) (real matrices with nonnegative off-diagonal entries, every row summing to zero, and strongly connected off-diagonal support).

**Theorem.** Let

$$
\chi(\beta,\gamma) = \Big(1 - \sum_{j}\frac{\gamma_j}{\beta_j}\Big)\Big(\sum_{j}\frac{1}{\beta_j}\Big)^{-1}, \qquad \pi_i^* = \frac{\gamma_i + \chi(\beta,\gamma)}{\beta_i},
$$

and let $Q^*$ be the rate matrix with $Q^*_{ij} = \beta_j^{-1}$ for $i \neq j$ and $Q^*_{ii} = -\sum_{k \ne i}\beta_k^{-1}$.

1. If $\gamma_i > -\chi(\beta,\gamma)$ for all $i$, then $\pi^* \in \mathcal{S}$, $Q^* \in \mathcal{Q}$, and

    $$
    \tau(\pi, Q^*) \ge \tau(\pi^*, Q^*) = \tau(\pi^*, Q) = \chi(\beta,\gamma) \quad \text{for all } \pi \in \mathcal{S},\ Q \in \mathcal{Q}.
    $$

    So $(\pi^*, Q^*)$ is a saddle point, and distributing susceptibles by $\pi^*$ caps the growth rate at $\chi(\beta,\gamma)$ whatever the infectives do.
2. If every recovery rate is positive, $\gamma_i > 0$ for all $i$, and $\chi(\beta,\gamma) < 0$, then $\inf_{\pi\in\mathcal{S}}\sup_{Q\in\mathcal{Q}}\tau(\pi, Q) < 0$, with the infimum and the supremum taken in the extended reals: some distribution of susceptibles makes the expected epidemic decline under every migration pattern of the infectives.
3. If the recovery rates are equal, $\gamma_i = g$ for all $i$, then $\gamma_i > -\chi(\beta,\gamma)$ for all $i$, and $\chi = (\sum_j\beta_j^{-1})^{-1} - g$.

## Remarks

The source's claims beyond the statement above. McVinish, Pollett and Shausan, Section 2.1, Corollary 2.2 (its mathematics typeset here): "Suppose $\chi(\beta,\gamma) < 0$. Then $\inf_{\pi\in\mathcal{S}}\sup_{Q\in\mathcal{Q}}\tau(\pi, Q) < 0$." The source states that "the recovery rates are all nonnegative" (Section 2.1, just before Corollary 2.2).

## Sources

- R. McVinish, P. K. Pollett and A. Shausan, "Limiting the spread of disease through altered migration patterns", arXiv:1508.00293 (2015), Section 2 (branching-process model and saddle-point formulation), Section 2.1 (Theorem 2.1, Corollary 2.2), <https://doi.org/10.48550/arXiv.1508.00293>. Published version: Journal of Theoretical Biology 393 (2016), 60–66, <https://doi.org/10.1016/j.jtbi.2015.12.019>; locators above refer to the arXiv version. As printed, Corollary 2.2 omits the hypothesis that every recovery rate is positive, without which it does not hold; the statement above includes it. Item 1 for recovery rates of any sign and item 3 for a negative common rate are derived here.
