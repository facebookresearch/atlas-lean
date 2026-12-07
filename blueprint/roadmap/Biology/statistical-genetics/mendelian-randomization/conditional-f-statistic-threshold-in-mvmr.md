# Conditional F-statistic threshold in MVMR

This page concerns how to judge, with individual-level data, whether genetic variants are jointly strong enough as instruments for several exposures in a multivariable Mendelian randomization (MVMR) analysis.

Consider multivariable MR with two exposures $X_1, X_2$ and $L$ independent variants $G_1, \dots, G_L$, used as instruments. Separate strong $F$-statistics for $X_1$ and $X_2$ are necessary but not sufficient. The instruments must predict $X_1$ conditionally on their prediction of $X_2$.

For $X_1$, the statistic is computed as follows. $X_2$ is regressed on the full set of variants (and any control variables) to give its prediction $\hat X_2$. $X_1$ is then regressed on $\hat X_2$ to give the two-stage least-squares estimate $\hat\delta$, and the residuals $X_1 - \hat\delta X_2$ are saved. These residuals are regressed on the full set of variants, and the $F$-statistic for the variants in this regression, with a degrees-of-freedom correction, is $F_c$ for $X_1$. With more exposures, the predictions of all the other exposures enter the second regression. Swapping the roles of the exposures gives $F_c$ for $X_2$.

**Definition.** Joint strength is measured by the Sanderson–Windmeijer **conditional $F$-statistic** $F_c$. Each exposure is regressed on the instrument-based predictions of the others, and $F_c$ tests whether the instruments still explain the residual variation. Values $F_c > 10$ for every exposure indicate adequate joint strength.

## Expansion

Unlike the single-exposure case, weak instruments in MVMR can bias each estimate in either direction.

## Sources

- E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, "An examination of multivariable Mendelian randomization in the single-sample and two-sample summary data settings", *International Journal of Epidemiology* 48(3) (2019), 713–727, <https://doi.org/10.1093/ije/dyy262> (PMC6734942), section "Testing the assumptions of MVMR", subsection "The individual-level data MVMR setting", "Instrument strength".
