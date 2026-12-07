# MISE of the conditional Monte Carlo estimator

This page concerns the conditional Monte Carlo (split-path) estimator of the distribution of a stochastic reaction network at a fixed time. It answers how the estimator's mean squared error, summed over all states, depends on the number of groups $n$, the number of branches per group $m$ and the split offset $h$.

**Setting.** A stochastic reaction network with $d$ species and reactions $r = 1,\dots,R$ (reaction vectors $\zeta_r \in \mathbb{Z}^d$, intensities $\lambda_r$) is the continuous-time Markov chain

$$X(t) = X(0) + \sum_{r=1}^R Y_r\Big(\int_0^t \lambda_r(X(s))\,ds\Big)\zeta_r$$

with independent unit-rate Poisson processes $Y_r$ and initial law $\nu$. Assume it is non-explosive. Let $t > 0$ be the fixed time of interest, let $P_\nu$ be the probability when $X(0)$ has law $\nu$, and write $p_t^\nu(x) = P_\nu(X(t) = x)$ for each state $x \in \mathbb{Z}_{\ge 0}^d$. Fix a split time $t - h$ with $h \in [0,t]$ and integers $n, m \ge 1$. Simulate $n$ independent paths $X_1,\dots,X_n$ on $[0, t-h]$. From each endpoint $X_i(t-h)$ simulate $m$ conditionally independent continuations $X_{i1},\dots,X_{im}$ on $[t-h, t]$, each equal to $X_i$ on $[0, t-h]$. The **conditional Monte Carlo** (split-path) estimator is

$$\hat p_t^\nu(x; n, m, h) = \frac1n\sum_{i=1}^n \frac1m\sum_{j=1}^m \mathbb{1}\{X_{ij}(t) = x\},$$

where $\mathbb{1}\{X_{ij}(t) = x\}$ is $1$ when $X_{ij}(t) = x$ and $0$ otherwise. The estimator is unbiased, and $m = 1$ (or $h = 0$) is the ordinary empirical estimator. Write $\mathbb{E}$ for the expectation over all simulated paths, and $\sum_x$ for the sum over all states $x \in \mathbb{Z}_{\ge 0}^d$. Write $X_{11}$ and $X_{12}$ for the first two continuations of the first group: both are equal to $X_1$ up to time $t-h$, and they are conditionally independent after it.

**Theorem (integrated mean squared error).** For all $n, m \ge 1$ and $h \in [0,t]$,

$$\mathbb{E}\Big[\sum_{x \in \mathbb{Z}_{\ge 0}^d}\big(\hat p_t^\nu(x;n,m,h) - p_t^\nu(x)\big)^2\Big] = \frac1n\Big[\frac1m + \Big(1 - \frac1m\Big)P_\nu\big(X_{11}(t) = X_{12}(t)\big) - \sum_x p_t^\nu(x)^2\Big],$$

where $X_{11}, X_{12}$ are two continuations sharing the path up to $t-h$.

## Proof sketch

Expanding the square and using that the $m$ continuations in a group are exchangeable and share their past, the variance per group is $\frac1m(1 - \sum_x p_t^\nu(x)^2)$ from within-group noise plus $(1 - \frac1m)$ times the excess collision probability $P_\nu(X_{11}(t) = X_{12}(t)) - \sum_x p_t^\nu(x)^2$ caused by the shared prefix.

## Sources

- David F. Anderson and Kurt W. Ehlert, "Conditional Monte Carlo for Reaction Networks", *SIAM Journal on Scientific Computing* 44 (2022), A993–A1019, <https://doi.org/10.1137/21m144267x>. Preprint version: arXiv:1906.05353 (2019), the mean integrated squared error theorem (Section 3, proved in the Proofs section; estimator definition in the Introduction), <https://doi.org/10.48550/arXiv.1906.05353>.
