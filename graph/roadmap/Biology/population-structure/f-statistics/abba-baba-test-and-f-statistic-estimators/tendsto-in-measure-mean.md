# Consistency in probability under summable autocovariances

Let $Z_0,Z_1,\ldots$ be square-integrable real random variables with common mean $m$
on a probability space with measure $P$. Measurability and probabilities are understood
in the completion. Suppose the covariance depends only on the lag: for a real sequence
$\gamma$ and all integers $i,h\ge 0$,

$$
\operatorname{Cov}(Z_i,Z_{i+h})=\gamma(h),\qquad
\sum_{h=0}^{\infty}|\gamma(h)|<\infty.
$$

Write $A_0=0$ and $A_L=L^{-1}\sum_{i=0}^{L-1}Z_i$ for positive integers $L$.
Then $A_L$ converges in probability to $m$: for every real $\varepsilon>0$,

$$
\lim_{L\to\infty}P\big(|A_L-m|\ge\varepsilon\big)=0.
$$
