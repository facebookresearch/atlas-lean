# Portfolio variance and diversification across uncorrelated assets

On a probability space, let $R_0,\ldots,R_{n-1}$ be square-integrable real returns for $n\ge 1$.
Write $\Sigma_{ij}=\operatorname{Cov}(R_i,R_j)$. For any real weights $w_0,\ldots,w_{n-1}$,

$$
\operatorname{Var}\left(\sum_{i=0}^{n-1} w_i R_i\right)=w^{\mathsf T}\Sigma w.
$$

Now let $(R_i)_{i\ge 0}$ be a sequence of square-integrable real returns with
$\operatorname{Cov}(R_i,R_j)=0$ whenever $i\ne j$ and $\operatorname{Var}(R_i)\le\sigma^2$
for every $i$, for a fixed $\sigma\in\mathbb R$. The variance $V_n$ of the equal-weight
portfolio of the first $n$ returns satisfies, for $n\ge 1$,

$$
V_n=\operatorname{Var}\left(\sum_{i=0}^{n-1}\frac{1}{n}R_i\right)
=\frac{1}{n^2}\sum_{i=0}^{n-1}\operatorname{Var}(R_i)\le\frac{\sigma^2}{n}.
$$

Thus $V_n\to 0$ as $n\to\infty$. At $n=0$ the sum is empty and $V_0=0$, with the convention $1/0=0$.

Proof. Expand the variance of the linear combination as the double sum of covariances; for uncorrelated returns only the diagonal terms remain.

## Sources

- S. R. Das, *Portfolio Optimization*, chapter of *Data Science: Theories, Models, Algorithms, and Analytics*, section "Diversification of a portfolio", <http://srdas.github.io/MLBook2/31_PortfolioOptimization.html>. The source states a special case or part of the statement; the rest is derived on this page.
