# Maximum power loss of a 3 df versus a 1 df test

This page asks how much power the 3 df association test for an X-chromosomal SNP can lose against the 1 df additive test when the simple additive model is the true one.

For a bi-allelic X-chromosomal SNP, code sex $S = 0$ for females and $S = 1$ for males. Let $G_A$ be the additive covariate, which counts copies of the non-baseline allele and depends on the assumed X-inactivation status. Let $G_D$ indicate female heterozygotes, and let $G_S = G_A \times S$. For a binary or continuous trait $Y$, with link $g$ of a generalized linear model, the 3 df test is the test of $\beta_A = \beta_D = \beta_{GS} = 0$ in

$$g(E[Y]) = \beta_0 + \beta_S S + \beta_A G_A + \beta_D G_D + \beta_{GS} G_S.$$

A correctly specified 1 df test is the test of $\beta_A = 0$ in $g(E[Y]) = \beta_0 + \beta_S S + \beta_A G_A$, with $G_A$ coded for the true X-inactivation status. It applies when there is no dominance effect, no skewed X-inactivation and no gene–sex interaction.

Let $T_k$ be a test statistic that follows a noncentral $\chi^2$ distribution with $k$ degrees of freedom and noncentrality $\lambda \ge 0$. A common noncentrality means the same $\lambda$ for $T_1$ and $T_3$. At significance level $\alpha$, $T_k$ rejects when it exceeds the upper $\alpha$ quantile of the central $\chi^2_k$ distribution. Its power is the probability of that event. The power loss is the power of $T_1$ minus the power of $T_3$.

**Proposition.** For noncentral $\chi^2$ statistics with a common noncentrality, the largest power loss of a 3 df test relative to a correctly specified 1 df test, over all noncentralities and significance levels, is about $18.8\%$ (at $\alpha \approx 0.0008$), and about $17.7\%$ at $\alpha = 5\times10^{-8}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The power bound depends only on the noncentrality and $\alpha$, so it holds for any 3 df versus correctly specified 1 df comparison.

## Sources

- B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694, <https://doi.org/10.1002/gepi.22422> (PMC9292551). Section 3.1.
