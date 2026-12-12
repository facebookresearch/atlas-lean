# Equal weights and proportional precisions give a ratio of two meta-analyses

Let $\iota$
be a finite set of genetic variants, with real associations $\hat\beta_{Xk}$ and $\hat\beta_{Yk}$
with a risk factor and an outcome and real standard errors $\sigma_{Xk}$ and $\sigma_{Yk}$ of
these, and suppose that $\sigma_{Xk}^{-2} = c\,\sigma_{Yk}^{-2}$ for every $k$, for a real
$c \ne 0$. Then with equal weights $w_k = 1$ the summarized-data allele score estimate
$\sum_k \hat\beta_{Yk} \sigma_{Yk}^{-2} / \sum_k \hat\beta_{Xk} \sigma_{Yk}^{-2}$ is the ratio

$$\frac{\sum_k \sigma_{Yk}^{-2} \hat\beta_{Yk} \big/ \sum_k \sigma_{Yk}^{-2}}{\sum_k
\sigma_{Xk}^{-2} \hat\beta_{Xk} \big/ \sum_k \sigma_{Xk}^{-2}}$$

of the inverse-variance weighted means of the variant–outcome and of the variant–risk-factor
associations, the estimates of two fixed-effect meta-analyses. Here $\sigma^{-2}$ is $0$ for
$\sigma = 0$, and a quotient by $0$ is $0$.

## Sources

- derived here, for S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.2, the paragraph after equation (2), which calls the estimate with equal weights equivalent to this ratio, as the $\sigma_{Xk}^{-2}$ are approximately proportional to the $\sigma_{Yk}^{-2}$.
