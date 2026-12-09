# Unbiased incidence and prevalence estimators

Serological surveys collect antibody measurements day by day while the antibody levels of infected people rise and wane. This page is about estimating the daily incidence of infection and the prevalence from such samples. The estimate uses no classification of the samples. It tracks the fraction of measurements that fall in one fixed domain.

**Model.** On day $T$ a sample yields an antibody measurement $\mathbf r\in\Omega$. Negatives have density $N(\mathbf r)$; an individual infected $t$ days earlier has density $R(\mathbf r,t)$, with $R(\cdot,0)=N$ (no detectable response on the day of infection). Let $f(t)$ be the fraction of the population infected on day $t$ and $q(T)=\sum_{t\le T}f(t)$ the prevalence. Positives on day $T$ have density $P(\mathbf r,T)=\sum_{t=0}^TR(\mathbf r,t)f(T-t)/q(T)$, and the measurement density is

$$Q(\mathbf r,T)=q(T)P(\mathbf r,T)+(1-q(T))N(\mathbf r)=N(\mathbf r)+\sum_{t=0}^{T-1}f(t)\big(R(\mathbf r,T-t)-N(\mathbf r)\big).$$

**Estimator.** Fix a measurable $D_P\subseteq\Omega$, the same on every day, and set $N_P=\int_{D_P}N$, $R_P(k)=\int_{D_P}R(\cdot,k)$; require $R_P(1)\ne N_P$, i.e. $D_P$ separates day-1 positives from negatives (otherwise the normalization below divides by zero; for example $D_P=\Omega$ gives $R_P(1)=N_P=1$). Let $\widehat Q_P(T)=\frac1S\sum_{i\le S}\mathbf 1_{D_P}(\mathbf r_i)$, where $\mathbf r_1,\dots,\mathbf r_S$ are the $S$ samples of day $T$, drawn independently from $Q(\cdot,T)$, and $\mathbf 1_{D_P}$ is the indicator function of $D_P$. With $\beta_P(T)=\frac{\widehat Q_P(T)-N_P}{R_P(1)-N_P}$ and $\alpha_P(k)=\frac{R_P(k)-N_P}{R_P(1)-N_P}$, the daily incidences solve the lower-triangular Toeplitz system

$$\widehat f(T-1)=\beta_P(T)-\sum_{t=0}^{T-2}\widehat f(t)\,\alpha_P(T-t),\qquad \widehat f(0)=\beta_P(1),$$

and $\widehat q(T)=\sum_{t\le T}\widehat f(t)$. An estimator is unbiased when its expectation equals the quantity it estimates. Here those quantities are $f(t)$ and $q(T)$ respectively.

**Theorem.** Each $\widehat f(t)$ and $\widehat q(T)$ is unbiased, for any such $D_P$ with $R_P(1)\ne N_P$; the choice affects only the variance.

## Depends on

None.

## Proof depends on

- [Unbiased Monte Carlo estimate of the domain mass](unbiased-monte-carlo-estimate-of-the-domain-mass.md)

## Expansion

Integrating $Q$ over $D_P$ gives $Q_P(T)-N_P=\sum_{t<T}f(t)(R_P(T-t)-N_P)$, where $Q_P(T)=\int_{D_P}Q(\cdot,T)$, a discrete convolution of incidence with a known kernel; since $\alpha_P(1)=1$ the system is unit lower-triangular and solved by forward substitution. Each $\beta_P(T)$ is affine in an unbiased Monte Carlo estimate, and the recursion is linear, so unbiasedness propagates.

## Sources

- P. Bedekar, A. J. Kearsley, P. N. Patrone, "Prevalence Estimation and Optimal Classification Methods to Account for Time Dependence in Antibody Levels", *Journal of Theoretical Biology* 559 (2023), 111375, Section 2.2 (Eqs. (festimate0), (qestimate)), Appendix A (Theorem A.2), <https://doi.org/10.1016/j.jtbi.2022.111375> (preprint arXiv:2208.02127).
