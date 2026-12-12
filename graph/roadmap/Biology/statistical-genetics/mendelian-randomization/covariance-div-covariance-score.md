# The instrumental-variable estimate of an allele score from per-variant associations

Let
$\mu$ be a finite measure, for instance the empirical distribution of a sample, and let $X$ (a
risk factor), $Y$ (an outcome) and $G_k$, for $k$ in a finite set $\iota$ (genetic variants), be
real square-integrable functions. Write
$\operatorname{cov}(U, V) = \int (U - \int U\,d\mu)(V - \int V\,d\mu)\,d\mu$ and
$\operatorname{var}(U) = \operatorname{cov}(U, U)$, the covariance and the variance when $\mu$ is a
probability measure. Suppose $\operatorname{var}(G_k) \ne 0$ for every $k$, and let
$\hat\beta_{Xk} = \operatorname{cov}(X, G_k) / \operatorname{var}(G_k)$ and
$\hat\beta_{Yk} = \operatorname{cov}(Y, G_k) / \operatorname{var}(G_k)$. Then for real weights
$w_k$ and the allele score $Z = \sum_k w_k G_k$, whether or not the $G_k$ are correlated,

$$\frac{\operatorname{cov}(Y, Z)}{\operatorname{cov}(X, Z)} = \frac{\sum_k w_k \hat\beta_{Yk}
\operatorname{var}(G_k)}{\sum_k w_k \hat\beta_{Xk} \operatorname{var}(G_k)},$$

where a quotient by $0$ is $0$.

## Sources

- S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.2, equation (1), for the sample covariances and variances of one dataset, with the remark that the calculation does not use that the variants are uncorrelated.
