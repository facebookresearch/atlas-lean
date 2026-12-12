# Exactness of the summarized-data estimate under proportional variances

Let $\mu$ be a
finite measure, for instance the empirical distribution of a sample, and let $X$ (a risk factor),
$Y$ (an outcome) and $G_k$, for $k$ in a finite set $\iota$ (genetic variants), be real
square-integrable functions. Write
$\operatorname{cov}(U, V) = \int (U - \int U\,d\mu)(V - \int V\,d\mu)\,d\mu$ and
$\operatorname{var}(U) = \operatorname{cov}(U, U)$. Let $\sigma_{Yk}$ be nonzero real numbers and
suppose that $\operatorname{var}(G_k) = c\,\sigma_{Yk}^{-2}$ for every $k$, for a real $c \ne 0$.
Let $\hat\beta_{Xk} = \operatorname{cov}(X, G_k) / \operatorname{var}(G_k)$ and
$\hat\beta_{Yk} = \operatorname{cov}(Y, G_k) / \operatorname{var}(G_k)$. Then for real weights
$w_k$ and the allele score $Z = \sum_k w_k G_k$, whether or not the $G_k$ are correlated,

$$\frac{\operatorname{cov}(Y, Z)}{\operatorname{cov}(X, Z)} = \frac{\sum_k w_k \hat\beta_{Yk}
\sigma_{Yk}^{-2}}{\sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2}},$$

the summarized-data allele score estimate, where a quotient by $0$ is $0$.

## Sources

- derived here, for S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.2, where the passage from equation (1) to equation (2) uses that $\operatorname{var}(G_k)$ is approximately proportional to $\sigma_{Yk}^{-2}$ when the variants explain a small proportion of the variance of the outcome.
