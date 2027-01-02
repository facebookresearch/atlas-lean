# Higher-order interconnections bound aggregate volatility from below

For a [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md) with input–output matrix $W = (w_{ij})$ and degrees $d_i$, and an integer $m \ge 1$, the *$(m+1)$th-order interconnectivity coefficient* is

$$\tau_{m+1}(W) = \sum_{i=1}^n \sum_{\substack{j_1, \dots, j_m,\ k_1, \dots, k_m \\ \text{all distinct}}} d_{j_1} d_{k_1}\, w_{j_m i}\, w_{k_m i} \prod_{s=1}^{m-1} w_{j_s j_{s+1}} \prod_{r=1}^{m-1} w_{k_r k_{r+1}}.$$


**Theorem.** Consider a sequence of such economies $\mathcal E_n$ with input–output matrices $W_n$ and coefficients of variation $CV_n$ of their degrees. Their log sectoral shocks are independent across sectors, with mean zero and variances in a fixed interval $(\underline\sigma^2, \bar\sigma^2)$ with $\underline\sigma > 0$. Let $y_n = v_n^{\top}\varepsilon_n$ be aggregate output, with $v_n$ the influence vector. Then for every integer $m \ge 2$,

$$(\operatorname{var} y_n)^{1/2} = \Omega\Bigl(\frac{1}{\sqrt n} + \frac{CV_n}{\sqrt n} + \frac{\sqrt{\tau_2(W_n)}}{n} + \dots + \frac{\sqrt{\tau_m(W_n)}}{n}\Bigr).$$

## Depends on

- [Aggregate output is an influence-weighted sum of sectoral shocks](aggregate-output-is-influence-weighted-sum-of-sectoral-shocks.md)
- [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md)
- [Degree of a sector](degree.md)
- [Coefficient of variation of the degrees](coefficient-of-variation.md)
- [Influence vector](influence-vector.md)
- [Second-order interconnectivity coefficient](second-order-interconnectivity-coefficient.md)

## Proof depends on

- [Second-order interconnections bound aggregate volatility from below](second-order-interconnections-bound-aggregate-volatility-from-below.md)
- [Variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md)

## Proof sketch

A proof must write out:

- the bound $\operatorname{var} y_n \ge \underline\sigma^2 \|v_n\|_2^2$, from [the variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md);
- the inequality

    $$v_n \ge \frac{\alpha}{n} \sum_{k=0}^m (1-\alpha)^k (W_n^{\top})^k \mathbf 1$$

    from the nonnegative Neumann series, and the resulting bound

    $$\|v_n\|_2^2 \ge \frac{\alpha^2}{n^2}\sum_{k=1}^m (1-\alpha)^{2k}\, \mathbf 1^{\top} W_n^k (W_n^{\top})^k \mathbf 1;$$

- the expansion of $\mathbf 1^{\top} W_n^k (W_n^{\top})^k \mathbf 1$ in the input–output weights, and its comparison with $\tau_{k+1}(W_n)$, including how the terms with repeated indices are bounded below or dropped.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Appendix D, the definition of the $(m+1)$th-order interconnectivity coefficient and Theorem A.4 with its proof sketch, pp. 2013–2014.
