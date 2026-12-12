# Online SGD sample complexity for single-index recovery

From uniform initialization on the upper half-sphere, online spherical SGD with step size $\delta_d / d$ achieves consistent recovery $m_M \to 1$ in $M = \alpha_d d$ samples once $\alpha_d \gg 1$ ($k^* = 1$), $\alpha_d \gg \log^2 d$ ($k^* = 2$), or $\alpha_d \gg d^{k^* - 2} \log^2 d$ ($k^* \ge 3$).

Let $d \ge 2$, suppose Ben Arous–Gheissari–Jagannath Assumptions A and B hold for a population loss on $\mathbb{S}^{d-1}$ with information exponent $k^* \ge 1$, and initialize $\theta_0 \sim \mu_d$ uniformly on the upper half-sphere $\{\theta \in \mathbb{S}^{d-1} : \langle \theta, \theta^* \rangle > 0\}$. Write $\alpha_c(d, 1) = 1$, $\alpha_c(d, 2) = \log d$, and $\alpha_c(d, k^*) = d^{k^* - 2}$ for $k^* \ge 3$.

1. **Consistent estimation (Theorem 1.3).** Let $M = \alpha_d d$ with $\alpha_d$ growing at most polynomially in $d$. If $(\alpha_d, \delta_d)$ satisfies $\alpha_d^{-1} \ll \delta_d \ll \alpha_d^{-1/2}$ (with per-step gradient multiplier $\delta_d / d$) and

$$
\begin{cases} \alpha_d \gg 1, & k^* = 1, \\[4pt] \alpha_d \gg \log^2 d, & k^* = 2, \\[4pt] \alpha_d \gg d^{k^* - 2} (\log d)^2, & k^* \ge 3, \end{cases}
$$

then online spherical SGD satisfies $m_d(\theta_M) = \langle \theta_M, \theta^* \rangle \to 1$ in probability and in $L^p$ for every $p \ge 1$ as $d \to \infty$.
2. **Linear-sample weak recovery for $k^* = 1$ (Theorem 3.3).** When $k^* = 1$, for every $\varepsilon > 0$ there exist $\eta > 0$ and $\alpha_0 > 0$ such that for every $\alpha > \alpha_0$, choosing $\delta > 0$ suitably achieves $\lim_{d \to \infty} \mathbb{P}_{\mu_d}(m_d(\theta_{\alpha d}) \ge 1 - \eta) \ge 1 - \varepsilon$.

## Depends on

- [Online spherical stochastic gradient descent](online-spherical-sgd-algorithm.md)
- [Difference inequality for online spherical SGD near the equator](online-sgd-equator-escape-martingale-decomposition.md)

## Proof depends on

- [Difference inequality for online spherical SGD near the equator](online-sgd-equator-escape-martingale-decomposition.md)
- [Spherical population risk and correlation expansion for single-index models](spherical-population-risk-correlation-expansion.md)

## Expansion

A complete expansion structures the proof of Theorem 1.3 and Theorem 3.3 in Ben Arous, Gheissari, and Jagannath (2021):

1. **Initialization quantile.** Verify that for $\theta_0 \sim \mu_d$, $\mathbb{P}(m_0 \ge c_\varepsilon d^{-1/2}) \ge 1 - \varepsilon/2$.
2. **Bihari–LaSalle discrete comparison and Doob's maximal inequality.** Apply Proposition 4.1 with Doob's $L^2$ maximal inequality to keep $m_t$ above a deterministic ODE lower barrier solving $\dot{u} = c \frac{\delta_d}{d} u^{k^* - 1}$, exiting the equatorial search phase in $O(d \cdot \alpha_c(d, k^*) (\log d)^2)$ steps.
3. **Descent-phase law of large numbers (Theorem 3.2).** Once $m_t$ reaches a constant threshold $\eta > 0$, show the trajectory concentrates around the population gradient flow and converges to $m_M \to 1$ in $O(d / \delta_d)$ steps.

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent on non-convex losses from high-dimensional inference*, Journal of Machine Learning Research 22(106) (2021), 1–51, Theorem 1.3, Theorem 3.2, and Theorem 3.3. <https://jmlr.org/papers/v22/20-1288.html>
