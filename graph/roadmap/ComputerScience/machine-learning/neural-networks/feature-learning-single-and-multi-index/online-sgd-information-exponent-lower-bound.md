# Information-exponent lower bound for online spherical SGD

For any information exponent $k^* \ge 1$, online spherical SGD from uniform upper-half-sphere initialization fails to escape the equator ($\sup_{t \le M} |m_t| \to 0$ in probability and $L^p$) whenever $M = \alpha_d d$ falls below $d \cdot \alpha_c(d, k^*)$ within the admissible step-size regime, establishing optimality up to $O((\log d)^2)$.

Suppose Ben Arous–Gheissari–Jagannath Assumptions A and B hold for a population loss on $\mathbb{S}^{d-1}$ with information exponent $k^* \ge 1$, let $M = \alpha_d d$, and set $\alpha_c(d, 1) = 1$, $\alpha_c(d, 2) = \log d$, and $\alpha_c(d, k^*) = d^{k^* - 2}$ for $k^* \ge 3$. Assume $(\alpha_d, \delta_d)$ (under step size $\delta_d / d$) satisfies (Ben Arous–Gheissari–Jagannath Theorem 1.4):

- for $k^* \in \{1, 2\}$: $\alpha_d \ll \alpha_c(d, k^*)$ and $\delta_d = O(1)$;
- for $k^* \ge 3$: $\alpha_d \ll \alpha_c(d, k^*)$ and $\delta_d = O(\alpha_d^{-1/2})$.

Then online spherical SGD started from $\theta_0 \sim \mu_d$ satisfies

$$
\sup_{0 \le t \le M} \bigl|m_d(\theta_t)\bigr| \to 0 \qquad \text{in probability and in } L^p \text{ for every } p \ge 1 \text{ as } d \to \infty.
$$

Together with Theorem 1.3, this proves that the sample-complexity thresholds $d \cdot \alpha_c(d, k^*)$ ($d$, $d \log d$, and $d^{k^* - 1}$) are optimal up to logarithmic factors $O((\log d)^2)$ across all three information-exponent regimes.

## Depends on

- [Online SGD sample complexity for single-index recovery](online-sgd-weak-recovery-sample-complexity.md)
- [Difference inequality for online spherical SGD near the equator](online-sgd-equator-escape-martingale-decomposition.md)

## Proof depends on

- [Spherical population risk and correlation expansion for single-index models](spherical-population-risk-correlation-expansion.md)

## Expansion

- Prove that for every $\varepsilon>0$ there is a $\Gamma>0$ such that $\mu_d\bigl(m_d(\theta)>\Gamma d^{-1/2}\bigr)<\varepsilon$ for every sufficiently large $d$ (used without proof in Ben Arous, Gheissari and Jagannath, 2021, Section 7, proof of Theorem 1.4).
- Prove that, writing $H=\ell-\Phi$ for the sample-wise error and $\nabla H_t=\nabla_{\mathbb S^{d-1}}H(\cdot\,;Y_t)$ for its spherical gradient at the sample of step $t$, online spherical SGD satisfies $m_d(\theta_t)\le m_d(\theta_{t-1})-\frac{\delta}{d}\nabla\Phi(\theta_{t-1})\cdot\theta^*-\frac{\delta}{d}\nabla H_t(\theta_{t-1})\cdot\theta^*$ at every step $t$ with $m_d(\theta_t)>0$ (Ben Arous, Gheissari and Jagannath, 2021, Section 7, proof of Theorem 1.4).
- Prove that, with $C_1$ the constant of Assumption B, for every $r>0$, $\sup_{T\le M}\sup_{\theta_0}\mathbb P_{\theta_0}\bigl(\max_{t\le T}\bigl|\frac{1}{\sqrt T}\sum_{j=0}^{t-1}\nabla H_{j+1}(\theta_j)\cdot\theta^*\bigr|\ge r\bigr)\le\frac{2C_1}{r^2}$ (Ben Arous, Gheissari and Jagannath, 2021, Section 4.4, Lemma 4.5).
- Prove that under the hypotheses on $(\alpha_d,\delta_d)$ above, for every $\eta>0$ and every $\Gamma>0$, $\sup_{\theta_0:\,m_d(\theta_0)<\Gamma d^{-1/2}}\mathbb P_{\theta_0}\bigl(\sup_{t\le M}m_d(\theta_t)>\eta\bigr)\to0$ as $d\to\infty$ (Ben Arous, Gheissari and Jagannath, 2021, Section 7, proof of Theorem 1.4).

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent on non-convex losses from high-dimensional inference*, Journal of Machine Learning Research 22(106) (2021), 1–51, Theorem 1.4. <https://jmlr.org/papers/v22/20-1288.html>
