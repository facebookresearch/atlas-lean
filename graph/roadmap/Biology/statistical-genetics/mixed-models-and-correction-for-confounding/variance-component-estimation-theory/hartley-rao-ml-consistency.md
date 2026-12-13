# Hartley-Rao asymptotics of maximum likelihood in the balanced one-way random model

In the balanced one-way random-effects model with a growing number of groups, the maximum-likelihood estimators of the two variance components are consistent and jointly asymptotically normal with explicit covariance, the simplest case of the Hartley–Rao theorem.

Let $y_{ij}=\mu+a_i+e_{ij}$, $i=1,\dots,q$, $j=1,\dots,r$, with fixed $r\ge2$, independent $a_i\sim N(0,\sigma_a^2)$ and $e_{ij}\sim N(0,\sigma_e^2)$, true values $\sigma_a^2>0$, $\sigma_e^2>0$, and $q\to\infty$; let $\mathrm{MSB}=\frac{r}{q-1}\sum_i(\bar y_{i\cdot}-\bar y_{\cdot\cdot})^2$ and $\mathrm{MSW}=\frac{1}{q(r-1)}\sum_{i,j}(y_{ij}-\bar y_{i\cdot})^2$.

**Theorem (Hartley and Rao, 1967; balanced one-way case).** Under the hypotheses above, with probability tending to one the maximum-likelihood estimators are $\hat\sigma_e^2=\mathrm{MSW}$ and $\hat\sigma_a^2=\bigl(\tfrac{q-1}{q}\mathrm{MSB}-\mathrm{MSW}\bigr)/r$, and

$$
\sqrt q\begin{pmatrix}\hat\sigma_a^2-\sigma_a^2\\ \hat\sigma_e^2-\sigma_e^2\end{pmatrix}\Rightarrow N\!\left(0,\begin{pmatrix}\frac{2}{r^2}\bigl[(\sigma_e^2+r\sigma_a^2)^2+\frac{\sigma_e^4}{r-1}\bigr] & -\frac{2\sigma_e^4}{r(r-1)}\\ -\frac{2\sigma_e^4}{r(r-1)} & \frac{2\sigma_e^4}{r-1}\end{pmatrix}\right).
$$

The proof uses that $\mathrm{MSB}$ and $\mathrm{MSW}$ are independent with $(q-1)\mathrm{MSB}/(\sigma_e^2+r\sigma_a^2)\sim\chi^2_{q-1}$ and $q(r-1)\mathrm{MSW}/\sigma_e^2\sim\chi^2_{q(r-1)}$; Hartley and Rao prove consistency and asymptotic normality for general mixed analysis-of-variance models under design conditions that this case satisfies.

## Depends on

None.

## Proof depends on

- [Chi-square law of the inverse-covariance quadratic form](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-quad-form-multivariate-gaussian.md)
- [Multivariate central limit theorem](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Balanced one-way random model and its mean squares.
2. Chi-square laws and independence of the mean squares; closed-form maximum-likelihood estimators.
3. Joint asymptotic normality by the central limit theorem and the delta method.

## Sources

- [H. O. Hartley and J. N. K. Rao, *Maximum-likelihood estimation for the mixed analysis of variance model*, Biometrika 54 (1967), 93-108](https://doi.org/10.1093/biomet/54.1-2.93)
- [S. R. Searle, G. Casella and C. E. McCulloch, Variance Components, Wiley (1992)](https://doi.org/10.1002/9780470316856)
