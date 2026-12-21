# Sub-Gaussian and contamination-robust univariate trimmed mean

Under finite variance and adversarial $\eta$-contamination, the sample-splitting univariate trimmed mean of Lugosi and Mendelson satisfies $|\hat{\mu} - \mu| \le 3 \mathcal{E}(4\varepsilon, X) + 2 \sigma_X \sqrt{\log(4/\delta)/N}$ with probability at least $1 - \delta$ for $\delta \ge e^{-N/4}$.

Let $N \ge 1$, let $X_1, \dots, X_{2N}$ be i.i.d. copies of a real random variable $X$ with mean $\mu$ and finite variance $\sigma_X^2$, and suppose an adversary arbitrarily corrupts at most $\eta (2N)$ observations to produce $\tilde{X}_1, \dots, \tilde{X}_{2N}$. Let $\delta \in [e^{-N/4}, 1)$ and set the trimming level $\varepsilon = 8\eta + 12 \frac{\log(4/\delta)}{N}$ (assuming $\varepsilon < 1/4$). Using the first half of size $N$ to compute empirical quantiles $\hat{\alpha} \le \hat{\beta}$ trimming a fraction $\varepsilon$ from each tail, define the **trimmed mean** on the second half by

$$
\hat{\mu} = \frac{1}{N} \sum_{i = N + 1}^{2N} \phi_{\hat{\alpha}, \hat{\beta}}(\tilde{X}_i), \qquad \phi_{a, b}(x) = \min\bigl(\max(x, a), b\bigr).
$$

Let $\mathcal{E}(p, X) = \max\bigl\{\mathbb{E}[|\bar{X}| \mathbf{1}\{\bar{X} \le Q_{p/2}(\bar{X})\}],\; \mathbb{E}[|\bar{X}| \mathbf{1}\{\bar{X} \ge Q_{1 - p/2}(\bar{X})\}]\bigr\}$ denote the larger of the two one-sided tail expectations of $\bar{X} = X - \mu$, where $Q_q(\bar{X})$ is the $q$-th quantile of $\bar{X}$ (Lugosi–Mendelson Equation (2.1)). Then (Lugosi–Mendelson 2021, Theorem 1, first assertion) with probability at least $1 - \delta$,

$$
|\hat{\mu} - \mu| \le 3 \mathcal{E}(4\varepsilon, X) + 2 \sigma_X \sqrt{\frac{\log(4/\delta)}{N}},
$$

where by Equation (2.6) of Lugosi and Mendelson $\mathcal{E}(p, X) \le \sigma_X \sqrt{8 p}$ for every finite-variance random variable $X$ (so $\mathcal{E}(4\varepsilon, X) \le \sigma_X \sqrt{32 \varepsilon}$).

## Depends on

- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Proof depends on

- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Hoeffding's inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md)

## Sources

- G. Lugosi and S. Mendelson, *Robust multivariate mean estimation: the optimality of trimmed mean*, The Annals of Statistics 49(1) (2021), 393–410, Section 2 and Theorem 1. <https://doi.org/10.1214/20-AOS1961>
