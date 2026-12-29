# Sub-Gaussian and contamination-robust univariate trimmed mean

For a law absolutely continuous with respect to Lebesgue measure and with finite variance, under adversarial $\eta$-contamination, the sample-splitting univariate trimmed mean of Lugosi and Mendelson satisfies $|\hat{\mu} - \mu| \le 3 \mathcal{E}(4\varepsilon, X) + 2 \sigma_X \sqrt{\log(4/\delta)/N}$ with probability at least $1 - \delta$ for $\delta \ge e^{-N/4}$.

Let $N \ge 1$, let $X_1, \dots, X_{2N}$ be i.i.d. copies of a real random variable $X$ whose law is absolutely continuous with respect to Lebesgue measure, with mean $\mu$ and finite variance $\sigma_X^2$, and suppose an adversary arbitrarily corrupts at most $\eta (2N)$ observations to produce $\tilde{X}_1, \dots, \tilde{X}_{2N}$. Let $\delta \in [e^{-N/4}, 1)$ and set the trimming level $\varepsilon = 8\eta + 12 \frac{\log(4/\delta)}{N}$ (assuming $\varepsilon < 1/4$). When $\varepsilon N$ is an integer, let $\hat{\alpha}$ and $\hat{\beta}$ be the $\varepsilon N$-th and $(1 - \varepsilon) N$-th smallest observations in the first corrupted half, in increasing order starting at 1. Apply the clipping map below to the second corrupted half and average; this is the **trimmed mean**

$$
\hat{\mu} = \frac{1}{N} \sum_{i = N + 1}^{2N} \phi_{\hat{\alpha}, \hat{\beta}}(\tilde{X}_i), \qquad \phi_{a, b}(x) = \min\bigl(\max(x, a), b\bigr).
$$

For $0 < p < 1$ let $\mathcal{E}(p, X) = \max\bigl\{\mathbb{E}[|\bar{X}| \mathbf{1}\{\bar{X} \le Q_{p/2}(\bar{X})\}],\; \mathbb{E}[|\bar{X}| \mathbf{1}\{\bar{X} \ge Q_{1 - p/2}(\bar{X})\}]\bigr\}$ denote the larger of the two one-sided tail expectations of $\bar{X} = X - \mu$, where $Q_q(\bar{X}) = \sup\{M \in \mathbb{R} : \mathbb{P}(\bar{X} \ge M) \ge 1 - q\}$ is the $q$-th quantile of $\bar{X}$ (Lugosi–Mendelson, Section 2: $Q_q$ in Equation (2.1), and $\mathcal{E}$ in the display after (2.3)). Then (Lugosi–Mendelson 2021, Theorem 1, first assertion) with probability at least $1 - \delta$,

$$
|\hat{\mu} - \mu| \le 3 \mathcal{E}(4\varepsilon, X) + 2 \sigma_X \sqrt{\frac{\log(4/\delta)}{N}},
$$

where by Equation (2.6) of Lugosi and Mendelson $\mathcal{E}(p, X) \le \sigma_X \sqrt{8 p}$ for every such $X$, whose law is absolutely continuous with respect to Lebesgue measure and which has finite variance (so $\mathcal{E}(4\varepsilon, X) \le \sigma_X \sqrt{32 \varepsilon}$).

## Depends on

None.

## Proof depends on

- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Bernstein's inequality](../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md)

## Sources

- G. Lugosi and S. Mendelson, *Robust multivariate mean estimation: the optimality of trimmed mean*, The Annals of Statistics 49(1) (2021), 393–410, Section 2 (the quantile (2.1) and the standing assumption of an absolutely continuous distribution after it, p. 6; the tail functional in the display after (2.3), p. 7; the estimator, p. 8; and (2.4)–(2.6)) and Theorem 1; read as arXiv:1907.11391v2, <https://arxiv.org/abs/1907.11391v2>. <https://doi.org/10.1214/20-AOS1961>
