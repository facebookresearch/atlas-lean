# Innovation whiteness test for sub-network switches

**Setting.** Observations $y_t \in \mathbb{R}^m$ of gene expression changes follow a linear-in-parameters model

$$y_t = H_t\,\theta_{\sigma(t)} + v_t, \qquad v_t \sim \mathcal{N}(0, R)\ \text{i.i.d.},\quad R \succ 0,$$

where the regressor matrices $H_t$ are deterministic (known in advance and not influenced by the noise), $\theta_1,\dots,\theta_K$ are the parameter vectors (edge weights) of $K$ static sub-networks, and $\sigma(t)\in\{1,\dots,K\}$ is a piecewise-constant switching signal. Run the Kalman filter for a *constant* parameter $\theta$ from a prior estimate $\hat\theta_0$ with covariance $P_0$:

$$S_t = H_tP_{t-1}H_t^\top + R,\quad K_t = P_{t-1}H_t^\top S_t^{-1},\quad \hat\theta_t = \hat\theta_{t-1} + K_t e_t,\quad P_t = (I - K_tH_t)P_{t-1},$$

with innovations $e_t = y_t - H_t\hat\theta_{t-1}$ and normalized innovations $\varepsilon_t = S_t^{-1/2}e_t$.

**Theorem.** Suppose $\sigma$ is constant on $[t_0, t_1]$ and the filter is restarted at $t_0$ from an estimate $(\hat\theta_{t_0-1}, P_{t_0-1})$ of $\theta_{\sigma(t_0)}$ that is unbiased, Gaussian with covariance $P_{t_0-1}$, and independent of $v_{t_0}, v_{t_0+1}, \dots$ (the source's assumption on the a priori estimate). Then $\varepsilon_{t_0},\dots,\varepsilon_{t_1}$ are independent $\mathcal{N}(0, I_m)$ vectors, and

$$Q = \sum_{t=t_0}^{t_1}\|\varepsilon_t\|^2 \sim \chi^2_{m(t_1-t_0+1)} .$$

A switch is declared when $Q$ exceeds the chi-square quantile at the chosen confidence level.

**Remark (converse).** Under the non-degeneracy assumption that a switch changes the predicted output inside the window, $H_t(\theta_{\sigma(t)} - \theta_{\sigma(t_0)}) \ne 0$ for some $t \in [t_0, t_1]$, the converse holds: if a switch occurs in $[t_0,t_1]$, some $\varepsilon_t$ with $t \in [t_0, t_1]$ has nonzero mean, so the normalized innovations are not i.i.d. standard normal. The argument is given in the Expansion.

**Scope.** The source applies its Theorem 1 and Corollaries 1–2 to the autoregressive model with $H_t = I_n \otimes y_{t-1}^\top$, where the regressors depend on past noise. Its Theorem 1 states that the innovation process "is an independent random sequence if and only if the network described by Equation (2) collapses to a static network", under the assumption that the initial estimate "is an a priori unbiased estimate" of the parameter and "is independent of" the noise. With $H_t$ depending on past observations this assumption does not make the innovations white, since $\hat\theta_{t-1}$ and $H_t$ are then correlated through the past noise. A version for that case would need a different assumption (for instance a Gaussian prior on $\theta$ and conditionally Gaussian filtering given the past observations) and an argument that the cited source does not give, so the page states the result for deterministic regressors only. For deterministic regressors the theorem is the innovations property of the Kalman filter for a linear Gaussian model with known time-varying matrices, which Anderson and Moore state as Theorem 3.1 of their Section 5.3 (the innovations of a Gaussian sequence are "zero mean and white") together with Eq. (4.13) of Section 5.4 (the innovations covariance $H_k'\Sigma_{k/k-1}H_k + R_k$, which is $S_t$ here); the converse is stated in this form by neither source, so the page presents it as a remark with its argument.

## Expansion

Under a constant parameter the model is a linear Gaussian state-space system with state $\theta$ and trivial dynamics, and the recursion above is its Kalman filter. With deterministic $H_t$ the estimation error $\theta - \hat\theta_{t-1}$ is a linear function of the initial error and of $v_{t_0},\dots,v_{t-1}$, Gaussian with mean $0$ and covariance $P_{t-1}$ and independent of $v_t$, so $e_t = H_t(\theta - \hat\theta_{t-1}) + v_t \sim \mathcal{N}(0, S_t)$. The innovations are the same linear functions of the initial error $\theta - \hat\theta_{t_0-1}$ and of $v_{t_0}, v_{t_0+1}, \dots$ as in Anderson and Moore's signal model with $F_k = I$, $G_k = 0$, measurement matrix $H_t$ and an initial state $x_0$ with $x_0 - \bar x_0 \sim \mathcal{N}(0, P_{t_0-1})$ independent of the noise, so they have the same joint law; there they are white (Section 5.3, Theorem 3.1) with covariance $S_t$ (Section 5.4, Eq. (4.13)), hence, being jointly Gaussian, independent, and $\varepsilon_t$ is standard normal. A sum of squares of independent standard normal coordinates is chi-square with $m$ degrees of freedom per time step. For the converse, write $\Delta_t = \theta_{\sigma(t)} - \theta_{\sigma(t_0)}$, a deterministic sequence. The filter is affine in the observations, so with a switch $e_t = e^0_t + m_t$, where $e^0_t$ is the innovation of the same filter on the observations $H_t\theta_{\sigma(t_0)} + v_t$ (white, $\mathcal{N}(0, S_t)$, by the first part) and $m_t$ is deterministic: with $\delta_{t_0-1} = 0$, $m_t = H_t(\Delta_t - \delta_{t-1})$ and $\delta_t = \delta_{t-1} + K_tm_t$, $\delta_t$ being the shift of the estimate's mean. If $m_t = 0$ for every $t \in [t_0, t_1]$, induction gives $\delta_t = 0$ throughout, hence $H_t\Delta_t = m_t = 0$ for every $t$ in the window, against the non-degeneracy assumption. So some $e_t$ has mean $m_t \ne 0$, and $\varepsilon_t = S_t^{-1/2}e_t$ is not standard normal. Repeating the test on sliding windows locates the change points, after which each segment is identified as a static network.

Statement prerequisites:

- [Kalman gain](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/gain.md)
- [Kalman filter update](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update.md)

Proof prerequisites:

- [The Kalman filter gives the conditional law given the whole observation history](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Sources

- J. Xiong, T. Zhou, "A Kalman-filter based approach to identification of time-varying gene regulatory networks", PLoS ONE 8(10) (2013) e74571, Theorem 1 and Corollaries 1–2 (Equations 5–10), <https://doi.org/10.1371/journal.pone.0074571>, PMCID PMC3792119.
- R. E. Kalman, "A new approach to linear filtering and prediction problems", Journal of Basic Engineering 82 (1960) 35–45, <https://doi.org/10.1115/1.3662552>.
- B. D. O. Anderson, J. B. Moore, *Optimal Filtering*, Prentice-Hall (1979), Chapter 5, Section 5.3 (Theorem 3.1, the innovations sequence) and Section 5.4 (Eqs. (4.1)–(4.2) and (4.13), the Kalman filter and the innovations covariance), <https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF>.
