# Dirichlet-multinomial law of prestige-biased role-model choice

**Model.** A generation has $N \ge 1$ role-models with trait values $A_1,\dots,A_N$ and $N$ copiers who choose a role-model one at a time. Let $K_{i,j}$ be the number of the first $i$ copiers who chose role-model $j$ ($K_{0,j}=0$). Copier $i$ [chooses](choice-prob.md) $j$ with probability

$$G_{i,j}=\frac{\alpha\,\beta(A_j+e)+(1-\alpha)K_{i-1,j}}{\alpha\sum_{k=1}^N\beta(A_k+e)+(1-\alpha)(i-1)},$$

where $\beta$ is a positive success-bias function, $e$ is the estimation error, the same for all copiers, and $0 < \alpha < 1$ weights success bias against prestige bias (the number of copiers a role-model already has); the [law](choice-law.md) of the sequence of choices is the one these probabilities give. Write $K_j$ for the number of copiers of role-model $j$ among the $N$, $\theta_j = \frac{\alpha}{1-\alpha}\beta(A_j+e)$ for the [urn weights](urn-weight.md) and $\theta_0=\sum_k\theta_k$.

**Theorem.** For every positive $\beta$, all trait values and estimation errors, and every $0 < \alpha < 1$:

1. $\mathbb E[K_j] = N\,G_{1,j}$, where $G_{1,j} = \beta(A_j+e)/\sum_k\beta(A_k+e)$ is the probability that the first copier chooses $j$, and $N\,G_{1,j} = \beta(A_j+e)/\overline{\beta(A+e)}$ with $\overline{\beta(A+e)} = \frac1N\sum_k\beta(A_k+e)$.
2. The count vector $K$ takes a value $k$ with the [Dirichlet–multinomial](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/dirichlet-multinomial-real.md) probability of parameters $N$ and $\theta$, which is the integral of the [multinomial](../../../../Probability/distributions/discrete/multinomial-distribution/multinomial-real.md) probability of $N$ and $p$ against the [Dirichlet law](../../../../Probability/distributions/continuous/dirichlet-distribution/dirichlet-law/dirichlet-measure.md) $\mathrm{Dir}(\theta)$ of $p$.
3. $\mathbb E[K_j] = N\theta_j/\theta_0$ and $\mathrm{Var}(K_j) = N\frac{\theta_j}{\theta_0}\bigl(1-\frac{\theta_j}{\theta_0}\bigr)\frac{N+\theta_0}{1+\theta_0}$.
4. As $\alpha \to 1^-$, the probability that $K = k$ tends to the multinomial probability of $N$ independent choices with probabilities $p_j = \beta(A_j+e)/\sum_k\beta(A_k+e)$.
5. The overdispersion factor $(N+\theta_0)/(1+\theta_0)$ is antitone in $\alpha$ on $(0,1)$ and tends to $N$ as $\alpha \to 0^+$.
6. As $\alpha \to 0^+$, the probability that all copiers choose role-model $j$ tends to $\beta(A_j+e)/\sum_k\beta(A_k+e)$, and the probability that all copiers choose one and the same role-model tends to $1$.

## Remarks

The source's claims beyond the statement above. Its Corollary 3.2 states that "The number of copiers of each role-model approximates a Dirichlet-multinomial distribution […] under the conditions of result 2". On relaxing its assumptions it reports: "First, we relaxed our assumption of constant estimation error […] Even when the estimation error variance is […], both the fixation probability and fixation time DMD approximations are accurate" (§3.2, "Numerical validation").

## Sources

- Egozi S, Ram Y, "Prestige bias in cultural evolutionary dynamics", R Soc Open Sci 2024 Jul 10;11(7):230650, Equations (2.6)-(2.11), Corollary 3.1, Result 3.2 and Corollary 3.2, <https://doi.org/10.1098/rsos.230650>, PMCID PMC11285825. The source states the first item for its success-bias function of equation (2.5) and gives the Dirichlet-multinomial law with parameter $G_1$ only as an approximation (Corollary 3.2); the first item for every positive $\beta$ and the other items, with the exact parameter $\theta$, are derived here from Result 3.2.
