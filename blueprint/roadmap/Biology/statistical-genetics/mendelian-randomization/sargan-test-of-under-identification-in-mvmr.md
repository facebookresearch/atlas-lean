# Sargan test of under-identification in MVMR

This page concerns how to test, with individual-level data, whether a multivariable Mendelian randomization (MVMR) model with two exposures is under-identified for one exposure, that is whether the variants can still predict that exposure once the other exposure has been predicted.

Consider multivariable MR with two exposures $X_1, X_2$ and $L$ independent variants $G = (G_1, \dots, G_L)$. Let $\pi_{1j}$ and $\pi_{2j}$ be the effects of variant $j$ on $X_1$ and $X_2$. The instruments must predict $X_1$ conditionally on their prediction of $X_2$, which fails if $(\pi_{1j})_j$ is proportional to $(\pi_{2j})_j$. Then the model is under-identified.

In the regression $X_1 = \delta_0 + \delta X_2 + u_1$, $\delta_0$ is an intercept, $\delta$ is a scalar slope and $u_1$ is an error term. $X_2$ is instrumented by the variants through the first stage $X_2 = \pi_0 + \pi_2 G + u_2$, where $\pi_0$ is an intercept, $\pi_2 = (\pi_{21}, \dots, \pi_{2L})$ and $u_2$ is an error term. The Sargan test fits this regression by two-stage least squares and regresses its residuals on the full set of variants. The statistic is the sample size times the $R^2$ of that regression, compared with a $\chi^2$ distribution whose degrees of freedom are the number of instruments minus the number of instrumented exposures.

The Sanderson–Windmeijer conditional $F$-statistic $F_c$ for $X_1$ is the $F$-statistic, with a degrees-of-freedom correction, for the variants in a regression on the variants of the residuals $X_1 - \hat\delta X_2$, where $\hat\delta$ is the two-stage least-squares estimate of $\delta$.

**Proposition.** Equivalently to the conditional $F$-statistic $F_c$, under-identification for $X_1$ is tested as a Sargan over-identification test of $X_1 = \delta_0 + \delta X_2 + u_1$, with $X_2$ instrumented by the variants.

## Expansion

The equivalence of this over-identification test of the individual-level construction with $F_c$ was shown separately.

## Sources

- E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, "An examination of multivariable Mendelian randomization in the single-sample and two-sample summary data settings", *International Journal of Epidemiology* 48(3) (2019), 713–727, <https://doi.org/10.1093/ije/dyy262> (PMC6734942), section "The two-sample summary data setting", subsection "Assessing instrument strength: heterogeneity is 'good'", Equation (11) and following text (equivalence credited to Windmeijer, 2018).
