# Sargan test for MVMR under-identification

This page concerns how to test, with individual-level data, whether a set of genetic variants can identify the effect of one exposure in a two-exposure multivariable Mendelian randomization model, by recasting the question as a test on an auxiliary instrumental-variable regression.

Consider multivariable MR with two exposures $X_1, X_2$ and $L$ independent variants $G = (G_1, \dots, G_L)$ used as instruments. Let $\pi_{kj}$ be the effect of variant $G_j$ on exposure $X_k$, and write $\pi_k = (\pi_{k1}, \dots, \pi_{kL})$. The instruments must predict $X_1$ conditionally on their prediction of $X_2$. This fails if $(\pi_{1j})_j$ is proportional to $(\pi_{2j})_j$, and then the model is under-identified for $X_1$.

The auxiliary model is

$$X_1 = \delta_0 + \delta X_2 + u_1, \qquad X_2 = \pi_0 + \pi_2 G + u_2,$$

where $\delta_0$ and $\pi_0$ are intercepts, $\delta$ is a scalar coefficient, and $u_1, u_2$ are error terms. Here $X_2$ is instrumented by the variants, that is, the first equation is estimated by two-stage least squares with $G$ as instruments.

The **Sargan over-identification test** of this model regresses its residuals on the full set of instruments. The statistic is the sample size times the $R^2$ of that regression. It is evaluated against a $\chi^2$ distribution whose degrees of freedom equal the number of instruments minus the number of instrumented variables.

The Sanderson–Windmeijer **conditional $F$-statistic** $F_c$ is the $F$-statistic for the instruments in a regression on $G$ of the residuals of $X_1$ after its regression on the instrument-based prediction of $X_2$.

**Proposition.** With individual-level data, and equivalently to the Sanderson–Windmeijer conditional $F$-statistic approach, under-identification for $X_1$ is tested as a Sargan over-identification test of $X_1 = \delta_0 + \delta X_2 + u_1$, with $X_2$ instrumented by the variants.

## Expansion

The equivalence of this over-identification test with $F_c$ was shown separately.

## Sources

- E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, "An examination of multivariable Mendelian randomization in the single-sample and two-sample summary data settings", *International Journal of Epidemiology* 48(3) (2019), 713–727, <https://doi.org/10.1093/ije/dyy262> (PMC6734942), section "The two-sample summary data setting", subsection "Assessing instrument strength: heterogeneity is 'good'", Equation (11).
