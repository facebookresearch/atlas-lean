# Summarized-data allele score estimator

Let $G_1,\dots,G_K$ be genetic variants used as instruments for a risk factor $X$ and an outcome $Y$. For each variant $k$ let $\hat\beta_{Xk}$ and $\hat\beta_{Yk}$ be estimates of its associations with $X$ and with $Y$, let $\sigma_{Yk}$ be the standard error of $\hat\beta_{Yk}$, treated as known, and let $w_k$ be a weight specified in advance. The summarized-data allele score estimate is

$$\hat\beta_{SSw}=\frac{\sum_k w_k\hat\beta_{Yk}\sigma_{Yk}^{-2}}{\sum_k w_k\hat\beta_{Xk}\sigma_{Yk}^{-2}}.$$

Here a quotient by $0$ is $0$: a variant with $\sigma_{Yk} = 0$ adds $0$ to both sums, and the estimate is $0$ when the denominator is $0$.

## Remarks

The source's claims beyond the statement above. Burgess, Dudbridge and Thompson (2016), Section 3.2: "With the weighted allele score ($Z=\sum_k w_kG_k$) used as a single IV, and writing cov for the sample covariance and var for the sample variance, the IV estimate is

$$\frac{\operatorname{cov}(Y,Z)}{\operatorname{cov}(X,Z)}=\frac{\operatorname{cov}(Y,\sum_k w_kG_k)}{\operatorname{cov}(X,\sum_k w_kG_k)}=\frac{\sum_k w_k\operatorname{cov}(Y,G_k)}{\sum_k w_k\operatorname{cov}(X,G_k)}=\frac{\sum_k w_k\hat\beta_{Yk}\operatorname{var}(G_k)}{\sum_k w_k\hat\beta_{Xk}\operatorname{var}(G_k)}\qquad(1)$$

as the association estimates are calculated as $\hat\beta_{Yk}=\operatorname{cov}(Y,G_k)/\operatorname{var}(G_k)$ for each $k = 1,\dots,K$ (similarly for each $\hat\beta_{Xk}$). [...] If the IVs explain a small proportion of variance in the outcome, then $\operatorname{var}(G_k)$ is approximately proportional to $\sigma_{Yk}^{-2}$, and so the allele score estimate based on summarized data ($\hat\beta_{SSw}$) is [equation (2)]. We note that at no point in this calculation have we made use of the fact that the genetic variants are uncorrelated. With equal weights, this is equivalent to performing separate inverse-variance weighted meta-analyses of the genetic associations with the outcome and of the genetic associations with the risk factor (as the $\sigma_{Xk}^{-2}$ parameters are approximately proportional to $\sigma_{Yk}^{-2}$) and then taking the ratio of the pooled estimates." Section 3.3: "the summary statistic estimate $\hat\beta_{SSt}$ can be calculated as

$$\hat\beta_{SSt}=\frac{\sum_k\hat\beta_{Xk}\hat\beta_{Yk}\sigma_{Yk}^{-2}}{\sum_k\hat\beta_{Xk}^2\sigma_{Yk}^{-2}}\qquad(4)$$

[...] If the weights $w_k$ in equation (2) are set to $\hat\beta_{Xk}$, then the summary statistic estimate $\hat\beta_{SSt}$ equals the allele score estimate using summarized data $\hat\beta_{SSw}$ [...]. In this case, the standard error in equation (5) equals the first term in equation (3)."

## Sources

- S. Burgess, F. Dudbridge, S. G. Thompson, *Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods*, Statistics in Medicine (2016), <https://doi.org/10.1002/sim.6835> (PMCID: PMC4832315). Section 3.2, equations (1)–(3), and Section 3.3, equations (4)–(5).
