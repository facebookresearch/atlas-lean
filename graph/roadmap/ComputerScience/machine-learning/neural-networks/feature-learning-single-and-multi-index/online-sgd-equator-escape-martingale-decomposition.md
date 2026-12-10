# Difference inequality for online spherical SGD near the equator

Under Ben Arous–Gheissari–Jagannath Assumptions A and B, online spherical SGD with step size $\delta / d$ below the critical threshold $\bar{\delta}_d(k)$ obeys a high-probability discrete super-solution inequality $m_t \ge m_0 / 2 + \frac{\delta a_k}{8 d} \sum_{j=0}^{t-1} m_j^{k-1}$ up to equator exit.

Let $d \ge 2$, and suppose a population loss on $\mathbb{S}^{d-1}$ with information exponent $k \ge 1$ satisfies Ben Arous–Gheissari–Jagannath Assumption A ($\varphi'(m) < 0$ on $(0, 1)$) and Assumption B on the sample-wise gradient noise $H(\theta; Y) = \ell(\theta; Y) - \Phi(\theta)$ (Equations (1.3)–(1.4)): there exist $C_1, \iota > 0$ such that

$$
\sup_{\theta \in \mathbb{S}^{d-1}} \mathbb{E}\bigl[(\nabla_{\mathbb{S}^{d-1}} H \cdot \theta^*)^2\bigr] \le C_1, \qquad \sup_{\theta \in \mathbb{S}^{d-1}} \mathbb{E}\bigl[\|\nabla_{\mathbb{S}^{d-1}} H\|_2^{4 + \iota}\bigr] \le C_1 \, d^{(4 + \iota)/2}.
$$

Let $D = D_d$, $\varepsilon = \varepsilon_d = O(1)$, $\alpha = \alpha_d$ grow at most polynomially in $d$, and let $\delta = \delta_d$ satisfy $\alpha \delta^2 \le \varepsilon$ and $\delta \le \bar{\delta}_d(k)$ (Equation (4.3): $\frac{a_1}{4 K \bar{L}}$ for $k = 1$, and $\frac{a_k \gamma^{k-2}}{K \bar{L} d^{(k-2)/2} \log d}$ for $k \ge 2$, where $a_k = c k$ and $\bar{L}$ is the gradient-bound constant of Equation (4.2)). Then (Proposition 4.1, Equations (4.3)–(4.6)) for every $\gamma > 0$ and $T \le \min(\alpha d, \bar{t})$ with $\bar{t} = d \gamma^2 / (D^2 \delta^2)$, there exists $\eta > 0$ such that uniformly over $\theta_0$ with $m(\theta_0) \ge \gamma / \sqrt{d}$, with probability at least $1 - C(K^{-1} + D^{-2}) - o(1)$, for all $t \le T \wedge \tau_{\gamma/(2\sqrt{d})}^- \wedge \tau_\eta^+$,

$$
m_t \ge \frac{m_0}{2} + \frac{\delta a_k}{8 d} \sum_{j=0}^{t-1} m_j^{k - 1} \qquad \Bigl(\text{and } m_t \ge \frac{m_0}{2} + \frac{\delta a_1}{8 d} t \text{ for } k = 1\Bigr).
$$

## Depends on

- [Online spherical stochastic gradient descent](online-spherical-sgd-algorithm.md)
- [Spherical population risk and correlation expansion for single-index models](spherical-population-risk-correlation-expansion.md)

## Proof depends on

- [Online spherical stochastic gradient descent](online-spherical-sgd-algorithm.md)
- [Spherical population risk and correlation expansion for single-index models](spherical-population-risk-correlation-expansion.md)

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent on non-convex losses from high-dimensional inference*, Journal of Machine Learning Research 22(106) (2021), 1–51, Equations (1.3)–(1.4) and Section 4, Proposition 4.1, Equations (4.3)–(4.6). <https://jmlr.org/papers/v22/20-1288.html>
