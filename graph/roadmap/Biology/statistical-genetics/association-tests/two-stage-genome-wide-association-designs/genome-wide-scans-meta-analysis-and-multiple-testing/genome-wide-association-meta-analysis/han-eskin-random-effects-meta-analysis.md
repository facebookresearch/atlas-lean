# Han–Eskin random-effects meta-analysis

In the setting of [fixed-effects meta-analysis as a likelihood-ratio test](fixed-effects-meta-analysis-as-a-likelihood-ratio-test.md), let the study estimates be independent, with $X_i\sim\mathcal N(\mu,V_i+\tau^2)$, $V_i>0$ and $\tau^2\ge0$, and test the null hypothesis of no association **and** no heterogeneity, $H_0:\mu=0,\ \tau^2=0$, against $(\mu,\tau^2)$ unrestricted with $\tau^2\ge0$. The likelihood-ratio statistic is

$$S_{\mathrm{New}}=-2\log\lambda=\sum_i\log\frac{V_i}{V_i+\hat\tau^2}+\sum_i\frac{X_i^2}{V_i}-\sum_i\frac{(X_i-\hat\mu)^2}{V_i+\hat\tau^2},$$

where $(\hat\mu,\hat\tau^2)$ maximize the likelihood of $X_i\sim\mathcal N(\mu,V_i+\tau^2)$ over $\mu\in\mathbb R$ and $\tau^2\ge0$, the maximizer $\hat\tau^2=0$ on the boundary included. When $\hat\tau^2=0$, $\hat\mu$ is the inverse-variance-weighted mean and $S_{\mathrm{New}}=Z_{FE}^2$.

## Proof sketch

Under the null the independent normal likelihood factors have variances $V_i$ and mean zero. At the alternative maximizer the factors have variances $V_i+\hat\tau^2$ and mean $\hat\mu$. Taking minus twice the log of their likelihood ratio gives the displayed sums. If $\hat\tau^2=0$, maximizing over $\mu$ gives the inverse-variance-weighted mean, and the difference of the two quadratic sums is $\hat\mu^2\sum_i 1/V_i=Z_{FE}^2$ (Han and Eskin, Eqs. (5)–(6)).

## Depends on

- [Fixed-effects meta-analysis as a likelihood-ratio test](fixed-effects-meta-analysis-as-a-likelihood-ratio-test.md)

## Remarks

The source's claims beyond the statement above. Han and Eskin propose estimating $(\hat\mu,\hat\tau^2)$ with an iteration due to Hardy and Thompson: given the current $\hat\tau^2$, the new $\hat\mu$ is the mean of the $X_i$ weighted by $1/(V_i+\hat\tau^2)$, and the new $\hat\tau^2$ is the mean of $(X_i-\hat\mu)^2-V_i$, with the new $\hat\mu$, weighted by $1/(V_i+\hat\tau^2)^2$ (Material and Methods, "New RE Approach"). The paper gives no step to keep the update nonnegative and no convergence result for a constrained iteration. In the same section they assert, referring to Self and Liang, that since $\mu$ is unrestricted and $\tau^2$ is restricted to $\tau^2 \ge 0$, $S_{\mathrm{New}}$ is asymptotically an equal mixture of $\chi^2_1$ and $\chi^2_2$, valid only when the number of studies is large; they state this without proof. They also report that with few studies this asymptotic $p$-value is too conservative at the genome-wide threshold, and give instead tables of $p$-values obtained by simulating the statistic under $X_i\sim\mathcal N(0,V_i)$. The reported tables use equal study sample sizes.

## Sources

- B. Han, E. Eskin, "Random-effects model aimed at discovering associations in meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011) 586–598, Material and Methods ("New RE Approach"), Equation (6), <https://doi.org/10.1016/j.ajhg.2011.04.014>, PMCID PMC3146723.
