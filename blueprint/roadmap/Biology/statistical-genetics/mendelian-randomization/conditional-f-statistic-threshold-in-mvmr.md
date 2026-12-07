# Conditional F-statistic threshold in MVMR

This page concerns how to judge, with individual-level data, whether genetic instruments are jointly strong enough for a multivariable Mendelian randomization (MVMR) analysis, when strong separate first-stage $F$-statistics for each exposure do not settle the question.

Consider multivariable MR with two exposures $X_1, X_2$ and $L$ independent variants $G = (G_1, \dots, G_L)$ used as instruments. Let $\pi_{kj}$ be the effect of variant $G_j$ on exposure $X_k$, for $k = 1, 2$.

Separate strong $F$-statistics for $X_1$ and $X_2$ are necessary but not sufficient. The instruments must predict $X_1$ conditionally on their prediction of $X_2$. This fails if $(\pi_{1j})_j$ is proportional to $(\pi_{2j})_j$, and then the model is under-identified. Nearly proportional effects give weak joint identification. The model is then identified, as the source puts it, when "there are at least two elements of π1 and π2 … that differ", but the exposures are only "weakly predicted in a joint sense".

The Sanderson–Windmeijer **conditional $F$-statistic** $F_c$ for $X_1$ is computed as follows:

1. Regress $X_2$ on the full set of instruments (and any control variables), and compute its predicted value $\hat X_2$.
2. Regress $X_1$ on $\hat X_2$ (and any control variables) to get the two-stage least-squares estimate $\hat\delta$, and save the residuals $X_1 - \hat\delta X_2$.
3. Regress these residuals on the full set of instruments (and any control variables). $F_c$ is the $F$-statistic for the effect of the instruments in this regression, with a degrees-of-freedom correction.

With more exposures, step 1 is repeated for each other exposure, and all these predictions go into the regression of step 2. $F_c$ for $X_2$ is computed with the roles of the exposures swapped. Thus each exposure is regressed on the instrument-based predictions of the others, and $F_c$ tests whether the instruments still explain the residual variation.

**Proposition.** With individual-level data, joint instrument strength is measured by the Sanderson–Windmeijer conditional $F$-statistic $F_c$. Values $F_c > 10$ for every exposure indicate adequate joint strength.

## Expansion

Unlike the single-exposure case, weak instruments in MVMR can bias each estimate in either direction.

## Sources

- E. Sanderson, G. Davey Smith, F. Windmeijer and J. Bowden, "An examination of multivariable Mendelian randomization in the single-sample and two-sample summary data settings", *International Journal of Epidemiology* 48(3) (2019), 713–727, <https://doi.org/10.1093/ije/dyy262> (PMC6734942), section "Testing the assumptions of MVMR", subsection "The individual-level data MVMR setting", "Instrument strength".
