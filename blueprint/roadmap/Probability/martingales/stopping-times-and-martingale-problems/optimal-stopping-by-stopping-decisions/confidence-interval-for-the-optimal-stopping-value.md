# Asymptotic confidence interval for the optimal stopping value

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), assume moreover that $E\,g(n, X_n)^2 < \infty$ for every $n$. Let $\hat L_K$ be the
[Monte Carlo estimate of the value of a stopping rule](monte-carlo-lower-bound-for-the-stopping-value.md) from independent copies $\varphi(Y^k)$ with mean $L$, and $\hat U_K$ the
[nested Monte Carlo upper bound](nested-monte-carlo-upper-bound-for-the-stopping-value.md) from independent copies $\xi^k$ with mean $U$, on one probability space (the two
families may depend on each other). Let $\hat\sigma_L^2$ and $\hat\sigma_U^2$ be the sample variances $\frac1{K-1}\sum_{k\le K}(\varphi(Y^k) - \hat L_K)^2$ and $\frac1{K-1}\sum_{k\le K}(\xi^k - \hat U_K)^2$, let
$\alpha \in (0, 1]$, and let $z$ be the $1 - \alpha/2$ quantile of the standard normal distribution. Then

$$
\limsup_{K \to \infty}P\Bigl(V_0 \notin \Bigl[\hat L_K - z\frac{\hat\sigma_L}{\sqrt K},\ \hat U_K + z\frac{\hat\sigma_U}{\sqrt K}\Bigr]\Bigr) \le \alpha .
$$

The source takes the midpoint $(\hat L_K + \hat U_K)/2$ as point estimate of $V_0$.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Monte Carlo estimate of the value of a stopping rule](monte-carlo-lower-bound-for-the-stopping-value.md)
- [Nested Monte Carlo upper bound for the optimal stopping value](nested-monte-carlo-upper-bound-for-the-stopping-value.md)

## Proof depends on

- [Convergence in probability via subsequential a.s. convergence](../../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Monte Carlo estimate of the value of a stopping rule](monte-carlo-lower-bound-for-the-stopping-value.md)
- [Nested Monte Carlo upper bound for the optimal stopping value](nested-monte-carlo-upper-bound-for-the-stopping-value.md)
- [Multivariate central limit theorem](../../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [Strong law of large numbers](../../../distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Continuous mapping for convergence in probability to a constant](../../../statistical-estimation/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)
- [Slutsky's theorem (ratio form)](../../../statistical-estimation/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)
- [Convergence in distribution through bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

Since $L \le V_0 \le U$, the event in the display is contained in

$$
\{L < \hat L_K - z\hat\sigma_L/\sqrt K\} \cup \{U > \hat U_K + z\hat\sigma_U/\sqrt K\},
$$

so it suffices to show that each of
these has limsup probability at most $\alpha/2$. Both reduce to one fact, applied to $Z_k = \varphi(Y^k)$ and to $Z_k = -\xi^k$: for independent, identically distributed
square-integrable $Z_k$ with mean $m$ and variance $s^2$, sample mean $\bar Z_K$ and sample standard deviation $S_K$, $\limsup_K P(m < \bar Z_K - zS_K/\sqrt K) \le \alpha/2$. If $s = 0$, then
$Z_k = m$ almost surely and the probability is $0$. Let $s > 0$. By the central limit theorem in $\mathbb R$ (a one-dimensional inner product space, with $Y \sim N(0, s^2)$, whose
projections $tY$ have variance $t^2s^2 = \operatorname{Var}(tZ_0)$), $\sqrt K(\bar Z_K - m) \to N(0, s^2)$ in distribution. $S_K^2$ $= \frac{K}{K-1}\bigl(\frac1K\sum_{k\le K}Z_k^2 - \bar Z_K^2\bigr)$, and the strong law
for the integrable $Z_k$ and $Z_k^2$ gives $S_K \to s$ almost surely, hence in probability, since almost sure convergence implies convergence in probability by the subsequence criterion. With $T_K = \sqrt K(\bar Z_K - m)/S_K$ ($0$ where $S_K = 0$), the ratio form of Slutsky's theorem gives
$T_K \to N(0, 1)$ in distribution, and by the characterization of convergence in distribution through bounded continuous functions the distribution functions converge at
every point, the standard normal distribution function $\Phi$ being continuous; so $P(T_K > z) \to 1 - \Phi(z) = \alpha/2$. Where $S_K > 0$ the event $m < \bar Z_K - zS_K/\sqrt K$ is $T_K > z$, and
$P(S_K = 0) \le P(|S_K - s| \ge s) \to 0$, so $\limsup_K P(m < \bar Z_K - zS_K/\sqrt K) \le \alpha/2$. The variables $\varphi(Y^k)$ and $\xi^k$ are square-integrable: $|\varphi(Y^k)|$ is bounded by a
sum of $|g(n, \cdot)|$ along the path, and $\hat C_n$ is square-integrable because the hypothesis of the nested page applied to $\Phi_{n+1}^2$ gives
$E\,\Phi_{n+1}(\tilde X^{n,j})^2$ $= E\,\Phi_{n+1}(X_{n+1}, \dots, X_N)^2 < \infty$. The source states the one-sided intervals as asymptotically valid at level $1 - \alpha/2$ and the union bound as
above.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 3.3, (19) and footnote 13. Read in the publisher's published version.
