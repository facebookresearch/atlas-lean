# Variance bound for a mean with summable autocovariances

On a probability space let $Z_0,Z_1,\ldots$ be square-integrable real functions,
measurable up to null sets. Suppose a sequence $\gamma(0),\gamma(1),\ldots$ of real numbers satisfies

$$
\operatorname{Cov}(Z_i,Z_{i+h})=\gamma(h)\quad(i,h\ge 0),
\qquad \sum_{h=0}^{\infty}|\gamma(h)|<\infty.
$$

For each integer $L\ge 0$,

$$
\operatorname{Var}\left(\frac{1}{L}\sum_{i=0}^{L-1} Z_i\right)
\le \frac{\gamma(0)+2\sum_{h=1}^{\infty}|\gamma(h)|}{L}.
$$

The means of the $Z_i$ need not coincide. For $L=0$ the sum is empty and division by zero
is taken to give zero, so both sides vanish.
