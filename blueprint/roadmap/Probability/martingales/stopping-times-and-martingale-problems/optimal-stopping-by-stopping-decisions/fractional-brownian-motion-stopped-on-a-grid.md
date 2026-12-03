# Optimally stopping a fractional Brownian motion on a grid

Let $H \in (0, 1]$ and let $(W_t)_{t \ge 0}$ be a fractional Brownian motion with Hurst parameter $H$ on a probability space: a centered process whose finite families
$(W_{s_1}, \dots, W_{s_k})$ have Gaussian laws, with $E[W_tW_s] = \frac12(t^{2H} + s^{2H} - |t - s|^{2H})$. Let $N \ge 1$, $t_n = n/N$, $X_0 = 0 \in \mathbb{R}^N$ and
$X_n = (W_{t_n}, W_{t_{n-1}}, \dots, W_{t_1}, 0, \dots, 0)$ $\in \mathbb{R}^N$ for $1 \le n \le N$, and $g(n, x) = x_1$. Then:

1. $\sigma(X_0, \dots, X_n) = \sigma(X_n)$ $= \sigma(W_{t_1}, \dots, W_{t_n})$, so $X$ is a Markov process for its natural filtration and the problem $V_0 = \sup_{\tau \in \mathcal T_0}E\,W_{t_\tau}$ is of
   the form treated in [stopping times built from stopping decisions](decision-stopping-times.md);
2. for every $\tau \in \mathcal T_0$, $t_\tau$ is a stopping time for the natural filtration $\mathcal G_t = \sigma(W_s : s \le t)$ of $W$, with values in $[0, 1]$; so $V_0$ is at most the
   supremum of $E\,W_\sigma$ over the $(\mathcal G_t)$-stopping times $\sigma$ with values in $[0, 1]$ for which $W_\sigma$ is integrable;
3. if $H = 1/2$, then $E\,W_{t_\tau} = 0$ for every $\tau \in \mathcal T_0$, so $V_0 = 0$.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Filtrations and stopping times](../filtrations-and-stopping-times.md)

## Proof depends on

- [Uncorrelated jointly Gaussian random vectors are independent](../../../distributions/continuous/multivariate-normal-distribution/indep-fun-of-covariance-eval.md)
- [Expectation of a product of independent functions factors](../../../laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md)

Item 1: $X_n$ lists $W_{t_1}, \dots, W_{t_n}$ and determines $X_0, \dots, X_{n-1}$, which gives the equality of σ-algebras, and then $E[f(X_{n+1}) \mid \mathcal F_n] = E[f(X_{n+1}) \mid X_n]$
trivially; $W_{t_n}$ is Gaussian, so $g(n, X_n)$ is integrable. Item 2: $\{t_\tau \le t\} = \bigcup_{n : t_n \le t}\{\tau = n\}$, and $\{\tau = n\} \in \sigma(W_{t_1}, \dots, W_{t_n})$ $\subseteq \mathcal G_{t_n} \subseteq \mathcal G_t$
for $t_n \le t$; $W_{t_\tau}$ is integrable, being bounded by $\sum_n |W_{t_n}|$. Item 3: for $H = 1/2$ the covariance is $\min(t, s)$. Let $\Delta_n = W_{t_n} - W_{t_{n-1}}$ ($W_{t_0} = W_0 = 0$ almost
surely, its variance being $0$). For $k < n$, $\operatorname{Cov}(\Delta_n, W_{t_k})$ $= \min(t_n, t_k) - \min(t_{n-1}, t_k) = 0$, and $(\Delta_n, W_{t_1}, \dots, W_{t_{n-1}})$ has a Gaussian law, being a
linear image of $(W_{t_1}, \dots, W_{t_n})$ (a continuous linear functional of it is one of $(W_{t_1}, \dots, W_{t_n})$); so $\Delta_n$ is independent of $(W_{t_1}, \dots, W_{t_{n-1}})$, hence of
$\mathbf 1_A$ for every $A \in \sigma(W_{t_1}, \dots, W_{t_{n-1}})$, and $E[\mathbf 1_A\Delta_n] = P(A)\,E\,\Delta_n = 0$. Since $W_{t_\tau} = \sum_{n=1}^N\mathbf 1_{\{\tau \ge n\}}\Delta_n$ almost surely and
$\{\tau \ge n\} = \Omega \setminus \{\tau \le n - 1\}$ $\in \sigma(W_{t_1}, \dots, W_{t_{n-1}})$, $E\,W_{t_\tau} = 0$. The source states item 3 for all bounded stopping times of a Brownian motion, citing
the optional stopping theorem; the grid version proved here is the one its discretized problem uses. That for $H \ne 1/2$ some bounded stopping time has
$E\,W_\tau > 0$ is cited in the source to Kulikov and Gusyatnikov (2016) and is not stated here.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 4.3: fractional Brownian motion, the case $H = 1/2$, the problem (24) and its 100-dimensional Markov reformulation. Read in the publisher's published version.
