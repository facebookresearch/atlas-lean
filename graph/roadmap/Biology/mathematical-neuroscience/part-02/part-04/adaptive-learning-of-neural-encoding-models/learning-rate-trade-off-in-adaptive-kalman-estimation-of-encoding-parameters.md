# Learning-rate trade-off in adaptive Kalman estimation of encoding parameters

The learning rate $s$ of an adaptive Kalman estimator of a fixed linear encoding parameter trades steady-state error against convergence speed: larger $s$ means a larger error covariance and faster contraction of the mean error.

**Model.** A neural feature $y_t$ is encoded linearly in a known regressor $v_t \in \mathbb{R}^n$, $y_t = \psi^\top v_t + z_t$, with independent Gaussian noise of variance $Z > 0$ and an unknown fixed parameter $\psi \in \mathbb{R}^n$, $n \ge 1$. The regressors are periodic with period $T \ge 1$, and their average information matrix has the eigendecomposition

$$H = \frac{1}{T}\sum_{t=1}^{T} Z^{-1} v_t v_t^\top = U\,\mathrm{diag}(h_1, \dots, h_n)\,U^\top,$$

with $U$ orthogonal and $0 < h_1 \le \dots \le h_n$. The analysis replaces the time-varying information matrices $Z^{-1} v_t v_t^\top$ by $H$. Here that approximation is made exact by the *averaged model* $y_t = B\psi + z_t$, with [observation matrix](averaged-observation.md) $B = \mathrm{diag}(\sqrt{h_1}, \dots, \sqrt{h_n})\,U^\top$, so that $B^\top B = H$, and independent standard Gaussian vectors $z_t$. The [estimator](averaged-belief.md) is the Kalman filter for the random walk $\psi_t = \psi_{t-1} + s_t$, $s_t \sim \mathcal{N}(0, sI_n)$, with observation matrix $B$ and unit noise covariance; its mean starts at an arbitrary $\mu_0$ and its covariance at the stationary [posterior covariance](posterior-covariance.md) $U\,\mathrm{diag}(\kappa_1, \dots, \kappa_n)\,U^\top$. The variance $s > 0$ is the *learning rate*. Write $g_t = \psi - m_t$ for the [estimation error](encoding-error.md) of the estimator's mean $m_t$, and, for $m = 1, \dots, n$,

$$\kappa_m = \frac{\sqrt{h_m^2 s^2 + 4h_m s} - h_m s}{2h_m}, \qquad e(h_m, s) = \frac{1}{\sqrt{h_m^2 + 4h_m/s}}, \qquad \rho(h_m, s) = \frac{\kappa_m}{\kappa_m + s}$$

([$\kappa$](kappa.md), [error variance](error-variance.md) and [mean factor](mean-factor.md)).

**Theorem** (the exact averaged-model form of Hsieh and Shanechi's Theorems 1–2). In the averaged model, for every learning rate $s > 0$:

1. The covariance of $g_t$ tends, as $t \to \infty$, to the [steady-state error covariance](steady-error-covariance.md) $\Sigma^*_\infty(s) = U\,\mathrm{diag}\big(e(h_1, s), \dots, e(h_n, s)\big)\,U^\top$, and each $e(h_m, \cdot)$ is strictly increasing on $(0, \infty)$.
2. The mean error contracts as $\mathbb{E}[g_{t+1}] = U\,\mathrm{diag}\big(\rho(h_1, s), \dots, \rho(h_n, s)\big)\,U^\top\,\mathbb{E}[g_t]$, where $\rho(h_m, s) = 1 - \big(\sqrt{h_m^2 s^2 + 4h_m s} - h_m s\big)/2 \in (0, 1)$, each $\rho(h_m, \cdot)$ is strictly decreasing on $(0, \infty)$, and $\rho(h_m, s) \le \rho(h_1, s)$. The slowest mode governs convergence: the contraction map has operator norm $\rho(h_1, s)$, and $\|\mathbb{E}[g_t]\| \le \rho(h_1, s)^t\,\|\psi - \mu_0\|$.

**Calibration.**

1. For $V > 0$ with $V^{-2} > h_1^2$, the rate $s_V = 4h_1/(V^{-2} - h_1^2)$ is positive, and a rate $s' > 0$ satisfies $\|\Sigma^*_\infty(s')\|_2 \le V$ if and only if $s' \le s_V$.
2. For $0 < E < 1$, $C > 0$ and a sampling interval $\Delta > 0$, put $q = E^{\Delta/C}$ and $s_E = (1 - q)^2/(h_1 q)$. Then $s_E > 0$, $\rho(h_1, s_E)^{C/\Delta} = E$, and a rate $s' > 0$ satisfies $\rho(h_1, s')^{C/\Delta} \le E$ if and only if $s' \ge s_E$.

Here $C/\Delta$ may be any positive real number. When it is an integer, $\rho(h_1, s)^{C/\Delta}$ bounds the relative mean error after time $C$.

## Remarks

The source's claims beyond the statement above.

- Methods: "By solving this recursive equation and taking the limit as $t \to \infty$ with some approximations, we express $\mathbf{S}^*_+$ as a function of the learning rate $s$. Similarly, by finding a recursive equation for $E[\mathbf{g}_t]$ as a function of $s$ and solving it using an approximation, we express the convergence time of $\mathrm{E}[\mathbf{g}_t]$ as a function of the learning rate $s$."
- Theorem 1: "Assume that the encoded state $\mathbf{v}_t$ in (1) is periodic with period $T$."

## Sources

- H. Hsieh, M. M. Shanechi, "Optimizing the learning rate for adaptive estimation of neural encoding models", PLoS Computational Biology 14 (2018) e1006168, Methods (encoding model (1), random-walk prior (2), Kalman recursions (3)–(6), Theorem 1 with equations (7)–(8), Theorem 2 with equation (9)), <https://doi.org/10.1371/journal.pcbi.1006168>.
