# Kleibergen K statistic for GMM without identification

In GMM, a score-type K statistic that combines the moment vector with a Jacobian estimator made asymptotically independent of it is chi-square with as many degrees of freedom as parameters at the true value, whether or not the parameter is identified.

**Setting.** Let $f_t(\theta)\in\mathbb R^k$ be moment functions with $\theta\in\mathbb R^p$, $k\ge p$, $E[f_t(\theta_0)]=0$, and $q_t(\theta)=\operatorname{vec}(\partial f_t(\theta)/\partial\theta')$. Write $\bar f(\theta)=T^{-1}\sum_tf_t(\theta)$ and $\bar q(\theta)=T^{-1}\sum_tq_t(\theta)$, and assume

$$
\sqrt T\begin{pmatrix}\bar f(\theta_0)\\ \bar q(\theta_0)-E\bar q(\theta_0)\end{pmatrix}\xrightarrow{d}N\left(0,\begin{pmatrix}V_{ff}&V_{fq}\\ V_{qf}&V_{qq}\end{pmatrix}\right),
$$

with $V_{ff}$ positive definite and consistent estimators $\hat V_{ff},\hat V_{qf}$. Consider either a fixed full-column-rank expected Jacobian $J_T=E[\partial\bar f(\theta_0)/\partial\theta']$, or a local Jacobian $J_T=C/\sqrt T$ for which the Gaussian limit of $\sqrt T\hat D(\theta_0)$ has full column rank almost surely. In particular, positive definiteness of $V_{qq}-V_{qf}V_{ff}^{-1}V_{fq}$ suffices in the local case. Let $\hat D(\theta_0)$ be the $k\times p$ matrix with $\operatorname{vec}\hat D=\bar q(\theta_0)-\hat V_{qf}\hat V_{ff}^{-1}\bar f(\theta_0)$, and

$$
K(\theta_0)=T\,\bar f'\hat V_{ff}^{-1}\hat D\bigl(\hat D'\hat V_{ff}^{-1}\hat D\bigr)^{-1}\hat D'\hat V_{ff}^{-1}\bar f,\qquad S(\theta_0)=T\,\bar f'\hat V_{ff}^{-1}\bar f ,
$$

evaluated at $\theta_0$.

**Theorem (Kleibergen 2005).** Under $H_0:\theta=\theta_0$, $\sqrt T\bar f(\theta_0)$ and $\sqrt T\hat D(\theta_0)$ are asymptotically independent, $\hat D(\theta_0)$ has full column rank with probability tending to one, and

$$
K(\theta_0)\xrightarrow{d}\chi^2_p,\qquad S(\theta_0)-K(\theta_0)\xrightarrow{d}\chi^2_{k-p},
$$

with the two limits independent. Tests combining $K$ with $S-K$, and the conditional likelihood ratio analogue based on a rank statistic for $\hat D$, are asymptotically similar under every identification strength.

## Depends on

- [Kleibergen K (score) test robust to weak instruments](kleibergen-k-score-test.md)
- [Stock-Wright GMM with weak identification](stock-wright-weak-gmm.md)

## Proof depends on

- [Kleibergen K (score) test robust to weak instruments](kleibergen-k-score-test.md)

## Sources

- F. Kleibergen (2005). [Testing Parameters in GMM Without Assuming that They Are Identified](https://doi.org/10.1111/j.1468-0262.2005.00610.x). *Econometrica* 73, 1103-1123.
