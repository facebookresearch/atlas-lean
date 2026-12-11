# With weights $\hat\beta_{Xk}$, the estimate is the inverse-variance weighted estimate

Let
$\iota$ be a finite set of genetic variants, with real associations $\hat\beta_{Xk}$ and
$\hat\beta_{Yk}$ with a risk factor and an outcome and real standard errors $\sigma_{Yk}$ of the
$\hat\beta_{Yk}$. With the weights $w_k = \hat\beta_{Xk}$, the summarized-data allele score
estimate $\sum_k w_k \hat\beta_{Yk} \sigma_{Yk}^{-2} / \sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2}$
is the inverse-variance weighted estimate

$$\hat\beta_{SSt} = \frac{\sum_k \hat\beta_{Xk} \hat\beta_{Yk} \sigma_{Yk}^{-2}}{\sum_k
\hat\beta_{Xk}^2 \sigma_{Yk}^{-2}},$$

and its leading-order standard error $\bigl(\sum_k w_k^2 \sigma_{Yk}^{-2}\bigr)^{1/2} /
\bigl|\sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2}\bigr|$ is
$\bigl(\sum_k \hat\beta_{Xk}^2 \sigma_{Yk}^{-2}\bigr)^{-1/2}$, the standard error of the
inverse-variance weighted estimate. Here a quotient by $0$ is $0$ and the power $-1/2$ of $0$ is
$0$, so both identities hold for all such data.

## Sources

- S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.3, equations (4) and (5) and the second paragraph after them: with the weights $w_k = \hat\beta_{Xk}$ the two estimates are equal, and the standard error (5) equals the first term of equation (3).
