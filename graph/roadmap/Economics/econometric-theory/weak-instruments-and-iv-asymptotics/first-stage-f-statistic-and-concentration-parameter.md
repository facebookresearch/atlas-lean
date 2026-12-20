# Asymptotic noncentral chi-square limit of the first-stage F-statistic

Under Staiger–Stock weak-instrument asymptotics with $m$ excluded instruments, the first-stage $F$-statistic converges in distribution to a noncentral $\chi^2_m(\mu^2) / m$ random variable governed by the concentration parameter $\mu^2$.

In the scalar-endogenous [linear IV model](linear-iv-model-and-2sls-estimator.md) with $n > m$ and $Z$ of full column rank $m$, assume the hypotheses of [Staiger–Stock weak-instrument asymptotics](staiger-stock-weak-instrument-asymptotics.md) together with $n^{-1} V^\top V \xrightarrow{p} \sigma_v^2 > 0$ (Staiger–Stock Assumption M), where $\Pi_n = C / \sqrt{n}$ and $\mu^2 = C^\top Q_{ZZ} C / \sigma_v^2$. Define the **first-stage $F$-statistic** testing $\Pi = 0$:

$$
F_n = \frac{X^\top P_Z X / m}{X^\top (I_n - P_Z) X / (n - m)}.
$$

**Lemma (Staiger–Stock 1997).** As $n \to \infty$, the denominator satisfies $X^\top (I_n - P_Z) X / (n - m) \xrightarrow{p} \sigma_v^2 > 0$, and

$$
m F_n \xrightarrow{d} \|\lambda + z_v\|_2^2 \sim \chi^2_m(\mu^2),
$$

a noncentral chi-square distribution with $m$ degrees of freedom and noncentrality parameter $\mu^2$ (hence $\mathbb{E}[F_\infty] = 1 + \mu^2 / m$).

**Proof sketch.** Since $(I_n - P_Z) Z = 0$, we have $X^\top (I_n - P_Z) X = V^\top V - V^\top P_Z V$; because $n^{-1} V^\top V \xrightarrow{p} \sigma_v^2$ and $V^\top P_Z V = O_p(1)$, the residual variance estimator converges in probability to $\sigma_v^2$. Meanwhile the numerator satisfies

$$
\frac{X^\top P_Z X}{\sigma_v^2} = \frac{1}{\sigma_v^2}\bigl(n^{-1/2} Z^\top X\bigr)^\top \left(\frac{Z^\top Z}{n}\right)^{-1} \bigl(n^{-1/2} Z^\top X\bigr) \xrightarrow{d} \|\lambda + z_v\|_2^2 \sim \chi^2_m(\mu^2),
$$

where $z_v \sim \mathcal{N}(0, I_m)$ and $\|\lambda\|_2^2 = \mu^2$.

## Depends on

- [Staiger–Stock weak-instrument local-to-zero asymptotics and 2SLS inconsistency](staiger-stock-weak-instrument-asymptotics.md)
- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md)

## Proof depends on

- [Staiger–Stock weak-instrument local-to-zero asymptotics and 2SLS inconsistency](staiger-stock-weak-instrument-asymptotics.md)
- [Slutsky's theorem (ratio form)](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)

## Sources

- Douglas Staiger and James H. Stock, "Instrumental Variables Regression with Weak Instruments", *Econometrica* 65(3):557–586, 1997, [doi:10.2307/2171753](https://doi.org/10.2307/2171753), Section 3, Assumption M and Theorem 1 (pp. 560–563).
