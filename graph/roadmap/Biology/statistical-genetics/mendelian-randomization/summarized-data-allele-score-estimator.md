# Summarized-data allele score estimator

Let $G_1,\dots,G_K$ be genetic variants used as instruments for a risk factor $X$ and an outcome $Y$. For each variant $k$ let $\hat\beta_{Xk}$ and $\hat\beta_{Yk}$ be estimates of its associations with $X$ and with $Y$, let $\sigma_{Yk}$ be the standard error of $\hat\beta_{Yk}$, treated as known, and let $w_k$ be a weight specified in advance. The summarized-data allele score estimate is

$$\hat\beta_{SSw}=\frac{\sum_k w_k\hat\beta_{Yk}\sigma_{Yk}^{-2}}{\sum_k w_k\hat\beta_{Xk}\sigma_{Yk}^{-2}}.$$

Here a quotient by $0$ is $0$: a variant with $\sigma_{Yk} = 0$ adds $0$ to both sums, and the estimate is $0$ when the denominator is $0$.

## Sources

- S. Burgess, F. Dudbridge, S. G. Thompson, *Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods*, Statistics in Medicine (2016), <https://doi.org/10.1002/sim.6835> (PMCID: PMC4832315). Section 3.2, equations (1)–(3), and Section 3.3, equations (4)–(5).
