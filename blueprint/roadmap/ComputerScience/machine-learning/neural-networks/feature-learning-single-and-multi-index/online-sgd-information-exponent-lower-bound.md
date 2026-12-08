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

- [Difference inequality for online spherical SGD near the equator](online-sgd-equator-escape-martingale-decomposition.md)

## Expansion

A complete expansion develops the lower bound of Theorem 1.4 in Ben Arous, Gheissari, and Jagannath (2021):

1. **Sub-threshold martingale and drift control.** Under $\delta_d = O(1)$ ($k^* \le 2$) or $\delta_d = O(\alpha_d^{-1/2})$ ($k^* \ge 3$), apply Proposition 4.1 up to the stopping time $\tau_\eta = \inf\{t : |m_t| \ge \eta\}$ to bound both the cumulative martingale $\sup_{t \le M \wedge \tau_\eta} |M_t|$ and the integrated drift $\sum_{t=0}^{M \wedge \tau_\eta - 1} \frac{\delta_d}{d} |m_t|^{k^* - 1}$.
2. **Bihari–LaSalle upper comparison.** Conclude that $\mathbb{P}(\tau_\eta \le M) \to 0$ for every $\eta > 0$ whenever $\alpha_d \ll \alpha_c(d, k^*)$, yielding convergence to $0$ in probability and (since $|m_t| \le 1$) in $L^p$ for every $p \ge 1$.

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent on non-convex losses from high-dimensional inference*, Journal of Machine Learning Research 22(106) (2021), 1–51, Theorem 1.4. <https://jmlr.org/papers/v22/20-1288.html>
