# Empirical Bayes moment estimators for single-cell counts

In the [Poisson sampling model of single-cell counts](poisson-sampling-model-of-single-cell-counts.md), with $n_{\mathrm{cells}}$ cells, depth $n_{\mathrm{reads}} > 0$, known size factors $\gamma_c > 0$ and counts $Y_{cg}$, write $(y)_k = y(y-1)\cdots(y-k+1)$ for the falling factorial of an integer $y \ge 0$, with $(y)_0 = 1$. For a gene $g$ and an integer $k \ge 1$, the empirical Bayes estimator of the $k$-th moment $M_{k,g}$ is

$$\hat M^{\mathrm{EB}}_{k,g} = \frac{1}{n_{\mathrm{cells}}} \sum_{c=1}^{n_{\mathrm{cells}}} \frac{(Y_{cg})_k}{(\gamma_c\, n_{\mathrm{reads}})^k},$$

and for two genes $g_1 \ne g_2$ the empirical Bayes estimator of the pairwise moment $M_{11,g_1g_2}$ is

$$\hat M^{\mathrm{EB}}_{11,g_1g_2} = \frac{1}{n_{\mathrm{cells}}} \sum_{c=1}^{n_{\mathrm{cells}}} \frac{Y_{cg_1}\, Y_{cg_2}}{(\gamma_c\, n_{\mathrm{reads}})^2}.$$

Both use only the counts of the genes concerned. For $k = 1$ the estimator is the average of the scaled counts $Y_{cg}/(\gamma_c n_{\mathrm{reads}})$; for $k \ge 2$ it differs from the plug-in average of $(Y_{cg}/(\gamma_c n_{\mathrm{reads}}))^k$.

## Remarks

The source's claims beyond the statement above. The source contrasts these estimators with the plug-in estimators, which average powers of the scaled counts and are biased upward by the Poisson noise; for instance the expected plug-in variance of the counts in the model without size factors is $\mathrm{Var}[X_{cg}] + \mathbb{E}[X_{cg}]$ (Supplementary Note 4, Eqs. (19) to (22) and Supplementary Table 1, pp. 30 to 31).

## Depends on

- [Poisson sampling model of single-cell counts](poisson-sampling-model-of-single-cell-counts.md)

## Proof depends on

None.

## Sources

- M. J. Zhang, V. Ntranos, D. Tse, "Determining sequencing depth in a single-cell RNA-seq experiment", Nature Communications 11 (2020) 774, Supplementary Information, Supplementary Note 5, Section 5.1, Eqs. (44) and (46), p. 34, and Supplementary Table 1, p. 31, <https://doi.org/10.1038/s41467-020-14482-y>.
