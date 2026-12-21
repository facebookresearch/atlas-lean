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

- Prove that for every $\zeta>0$ there is a $\gamma>0$ such that $\mu_d\bigl(m_d(\theta)<\gamma/\sqrt d\bigr)<\zeta/3$ for every sufficiently large $d$ (used without proof in Ben Arous, Gheissari and Jagannath, 2021, Section 6.1).
- Prove that under Assumptions A and B, if $\alpha=\alpha_d$ grows at most polynomially in $d$, $\varepsilon=O(1)$, $D=D_d$, and $\delta=\delta_d$ satisfies $\alpha\delta^2\le\varepsilon$ and $\delta\le\bar\delta_d(k^*)$, then for every $\gamma>0$ and $T\le\min(\alpha d,\bar t)$ with $\bar t=d\gamma^2/(D^2\delta^2)$ there is an $\eta>0$ such that, uniformly over $\theta_0$ with $m_d(\theta_0)\ge\gamma/\sqrt d$, with probability at least $1-C(K^{-1}+D^{-2})-o(1)$, $m_t\ge\frac{m_0}{2}+\frac{\delta a_{k^*}}{8d}\sum_{j=0}^{t-1}m_j^{k^*-1}$ for every $t\le T\wedge\tau^-_{\gamma/(2\sqrt d)}\wedge\tau^+_\eta$, with $\bar\delta_d(k^*)$, $a_{k^*}$, $K$ and $C$ as on that page ([Difference inequality for online spherical SGD near the equator](online-sgd-equator-escape-martingale-decomposition.md)).
- Prove that if, for some $\varrho\in(0,1]$, the population loss $\varphi$ is differentiable with $\varphi'<0$ on $(0,\varrho)$, Assumption B holds, the population loss has information exponent $k^*$ and $(\alpha_d,\delta_d)$ are as in item 1, then there is an $\eta>0$ such that for every $\gamma>0$, $\lim_{d\to\infty}\inf_{\theta_0:\,m_d(\theta_0)\ge\gamma/\sqrt d}\mathbb P_{\theta_0}(\tau^+_\eta<\alpha_d d)=1$, where $\tau^+_\eta=\inf\{t:m_d(\theta_t)>\eta\}$ (Ben Arous, Gheissari and Jagannath, 2021, Section 3.1, Theorem 3.1).
- Prove that under Assumption A, for every $\delta=O(1)$ and every initialization $\bar\theta_0$ with $\lim_{d\to\infty}m_d(\bar\theta_0)>0$, the population dynamics $\bar\theta_t$, which is online spherical SGD with the population gradient $\nabla\Phi$ in place of the sample gradient, satisfies $\lim_{T\to\infty}\lim_{d\to\infty}m_d(\bar\theta_{\lfloor Td/\delta\rfloor})=1$ (stated without proof in Ben Arous, Gheissari and Jagannath, 2021, Section 3.2).
- Prove that under Assumptions A and B, for every $\eta>0$, if online spherical SGD and the population dynamics start at the same point $\theta_0=\bar\theta_0$ with $m_d(\theta_0)=\eta$, and $\alpha_d\to\infty$ and $\alpha_d\delta_d^2\to0$, then $\sup_{\ell\le M}|m_d(\theta_\ell)-m_d(\bar\theta_\ell)|\to0$ in probability (Ben Arous, Gheissari and Jagannath, 2021, Section 3.2, Theorem 3.2).

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent on non-convex losses from high-dimensional inference*, Journal of Machine Learning Research 22(106) (2021), 1–51, Theorem 1.3, Theorem 3.2, and Theorem 3.3. <https://jmlr.org/papers/v22/20-1288.html>
