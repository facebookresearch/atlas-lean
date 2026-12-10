# Unbiased Monte Carlo estimate of the domain mass

On each day of a serological survey, a fixed number of antibody measurements is collected, and one counts how many fall in a fixed domain of measurement space. This page asks whether that fraction is an unbiased estimate of the probability that a measurement taken that day lands in the domain.

**Model.** On day $T$ a sample yields an antibody measurement $\mathbf r\in\Omega$. Negatives have density $N(\mathbf r)$; an individual infected $t$ days earlier has density $R(\mathbf r,t)$, with $R(\cdot,0)=N$ (no detectable response on the day of infection). Let $f(t)$ be the fraction of the population infected on day $t$ and $q(T)=\sum_{t\le T}f(t)$ the prevalence. Positives on day $T$ have density $P(\mathbf r,T)=\sum_{t=0}^TR(\mathbf r,t)f(T-t)/q(T)$, and the measurement density is

$$Q(\mathbf r,T)=q(T)P(\mathbf r,T)+(1-q(T))N(\mathbf r)=N(\mathbf r)+\sum_{t=0}^{T-1}f(t)\big(R(\mathbf r,T-t)-N(\mathbf r)\big).$$

**Estimator.** Fix a measurable $D_P\subseteq\Omega$, the same on every day. Let $Q_P(T)=\int_{D_P}Q(\cdot,T)$ be the probability that a measurement taken on day $T$ falls in $D_P$. Let $\widehat Q_P(T)=\frac1S\sum_{i\le S}\mathbf 1_{D_P}(\mathbf r_i)$, where $\mathbf r_1,\dots,\mathbf r_S$ are the $S$ samples of day $T$, drawn independently from $Q(\cdot,T)$, and $\mathbf 1_{D_P}$ is the indicator function of $D_P$. An estimator is unbiased when its expectation equals the quantity it estimates, here $Q_P(T)$.

**Lemma.** Every $\widehat Q_P(T)$ is unbiased: for every day $T$ and any such $D_P$, $E\big(\widehat Q_P(T)\big)=Q_P(T)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Bedekar, A. J. Kearsley, P. N. Patrone, "Prevalence Estimation and Optimal Classification Methods to Account for Time Dependence in Antibody Levels", *Journal of Theoretical Biology* 559 (2023), 111375, Section 2.2 (Eq. (QPestimate)), Appendix A (Lemma A.1), <https://doi.org/10.1016/j.jtbi.2022.111375> (preprint arXiv:2208.02127).
