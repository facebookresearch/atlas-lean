# Leading-order variance of the summarized-data allele score estimate

Let $\iota$ be a
finite set of genetic variants, with real weights $w_k$, real associations $\hat\beta_{Xk}$ with
the risk factor, treated as fixed, and real standard errors $\sigma_{Yk}$. Let the associations
$\hat\beta_{Yk}$ with the outcome be real square-integrable random variables on a probability
space that are pairwise uncorrelated, with $\operatorname{var}(\hat\beta_{Yk}) = \sigma_{Yk}^2$.
Then the summarized-data allele score estimate
$\hat\beta_{SSw} = \sum_k w_k \hat\beta_{Yk} \sigma_{Yk}^{-2} / \sum_k w_k \hat\beta_{Xk}
\sigma_{Yk}^{-2}$ has variance

$$\operatorname{var}(\hat\beta_{SSw}) = \frac{\sum_k w_k^2 \sigma_{Yk}^{-2}}{\bigl(\sum_k w_k
\hat\beta_{Xk} \sigma_{Yk}^{-2}\bigr)^2}$$

and standard deviation $\bigl(\sum_k w_k^2 \sigma_{Yk}^{-2}\bigr)^{1/2} / \bigl|\sum_k w_k
\hat\beta_{Xk} \sigma_{Yk}^{-2}\bigr|$. Here a quotient by $0$ is $0$: a variant with
$\sigma_{Yk} = 0$ adds $0$ to every sum, and both sides are $0$ when
$\sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2} = 0$.

## Sources

- the first term of the delta-method standard error of S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.2, equation (3), stated for uncorrelated variants. The variance with the $\hat\beta_{Xk}$ fixed is derived here.
