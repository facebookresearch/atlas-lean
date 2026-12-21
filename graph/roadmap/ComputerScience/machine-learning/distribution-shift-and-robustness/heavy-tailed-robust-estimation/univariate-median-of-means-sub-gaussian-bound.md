# Sub-Gaussian deviation bound for univariate median-of-means

Partitioning $n$ i.i.d. finite-variance samples into $k = \lceil 8 \log(1/\delta) \rceil$ blocks of size $m = \lfloor n/k \rfloor$, Chebyshev's inequality on each block mean and Hoeffding's inequality on block failure indicators prove $\mathbb{P}(|\hat{\mu}_{\mathrm{MoM}} - \mu| > 2\sigma/\sqrt{m}) \le e^{-k/8} \le \delta$ under variance alone.

Let $X_1, \dots, X_n$ be i.i.d. real random variables with mean $\mu \in \mathbb{R}$ and finite variance $\sigma^2 < \infty$. Let $\delta \in (0, 1)$, set $k = \lceil 8 \log(1/\delta) \rceil \ge 1$, assume $n \ge k$, and let $m = \lfloor n / k \rfloor \ge 1$. Then the univariate median-of-means estimator $\hat{\mu}_{\mathrm{MoM}} = \operatorname{med}(\bar{X}_1, \dots, \bar{X}_k)$ satisfies (Lugosi–Mendelson Theorem 2)

$$
\mathbb{P}\left(|\hat{\mu}_{\mathrm{MoM}} - \mu| > \frac{2 \sigma}{\sqrt{m}}\right) \le e^{-k/8} \le \delta.
$$

Each block mean $\bar{X}_j$ has mean $\mu$ and variance $\sigma^2 / m$, so Chebyshev's inequality yields $q = \mathbb{P}(|\bar{X}_j - \mu| > 2\sigma/\sqrt{m}) \le 1/4$ (and $q = 0$ when $\sigma = 0$). If strictly fewer than $k/2$ block means leave $[\mu - 2\sigma/\sqrt{m}, \mu + 2\sigma/\sqrt{m}]$, then $\hat{\mu}_{\mathrm{MoM}}$ lies inside that interval. Hence the i.i.d. indicators $Z_j = \mathbf{1}\{\left|\bar{X}_j - \mu\right| > 2\sigma/\sqrt{m}\}$ satisfy $\mathbb{P}(\frac{1}{k} \sum_{j=1}^k Z_j \ge \frac{1}{2}) \le \exp(-2 k (\frac{1}{2} - q)^2) \le e^{-k/8} \le \delta$ by Hoeffding's inequality.

## Depends on

- [Univariate median-of-means estimator](univariate-median-of-means-estimator.md)
- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)

## Proof depends on

- [Univariate median-of-means estimator](univariate-median-of-means-estimator.md)
- [Variance of the sample mean](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/variance-sample-mean.md)
- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [The median lies in an interval holding a strict majority](../../../../Probability/concentration-inequalities/median-of-means-amplification/sample-median-mem-icc.md)
- [Hoeffding's inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md)

## Sources

- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Theorem 2. <https://doi.org/10.1007/s10208-019-09427-x>
- L. Devroye, M. Lerasle, G. Lugosi, and R. I. Oliveira, *Sub-Gaussian mean estimators*, The Annals of Statistics 44(6) (2016), 2695–2725, Section 2. <https://doi.org/10.1214/16-AOS1440>
