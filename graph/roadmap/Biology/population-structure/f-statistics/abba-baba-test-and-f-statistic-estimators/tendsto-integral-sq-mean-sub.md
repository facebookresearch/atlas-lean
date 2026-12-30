# Mean-square consistency under summable autocovariances

On a probability space let $Z_0,Z_1,\ldots$ be square-integrable real functions,
measurable up to null sets, with common mean $m$. Write $\gamma(h)=\operatorname{Cov}(Z_0,Z_h)$ for integer lags
$h\ge 0$. Assume that $\operatorname{Cov}(Z_i,Z_{i+h})=\gamma(h)$ for all integers
$i,h\ge 0$ and that $\sum_{h=0}^{\infty}|\gamma(h)|<\infty$.

For $L\ge 1$ let $A_L=L^{-1}\sum_{i=0}^{L-1} Z_i$, and set $A_0=0$. Then the sample
mean converges to $m$ in mean square:

$$
\lim_{L\to\infty}\mathbb E\big[(A_L-m)^2\big]=0.
$$

See also the [variance bound](variance-mean-le.md) and
[convergence in probability](tendsto-in-measure-mean.md).
