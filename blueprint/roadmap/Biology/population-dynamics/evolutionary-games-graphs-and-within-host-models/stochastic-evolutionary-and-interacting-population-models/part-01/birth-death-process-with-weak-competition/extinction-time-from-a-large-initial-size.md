# Extinction time from a large initial size

This page concerns a birth–death process with a small competition rate that starts from a number of individuals of order one over the competition rate. It asks how the mean and the law of its extinction time behave as the competition rate tends to zero, in the supercritical, subcritical and critical regimes.

Let $X_\theta$ be the birth–death process on $\{0,1,2,\dots\}$ with birth rate $i\lambda$ and death rate $i\mu + i(i-1)\theta$ in state $i$: each individual reproduces at rate $\lambda$, dies of natural causes at rate $\mu$, and each ordered pair of individuals produces a competitive death at rate $\theta > 0$. The quadratic death term makes extinction certain; let $\tau_\theta$ be the extinction time.

The initial sizes $m_\theta$ are positive integers that depend on $\theta$, and $a > 0$ is the limit of $\theta m_\theta$. Here $\mathbb P$ and $\mathbb E$ are the probability and the expectation for $X_\theta$ started at $m_\theta$, and $x \ge 0$ is a real number. The relation $f \sim g$ means that $f/g \to 1$, $o(1)$ is a term that tends to $0$, and $\ln$ is the natural logarithm. The Euler constant is $\gamma = \lim_{n\to\infty}\big(\sum_{k=1}^n k^{-1} - \ln n\big) \approx 0.577$. The standard Gumbel distribution has distribution function $e^{-e^{-x}}$. Define

$$c_1 = \frac{\lambda}{(\lambda-\mu)^2}\sqrt{\frac{2\pi}{\mu}}, \qquad c_2 = \lambda - \mu - \mu\ln\frac{\lambda}{\mu} \qquad (\lambda > \mu).$$

**Theorem.** Let $X_\theta(0) = m_\theta$ with $\theta m_\theta \to a > 0$. As $\theta \to 0$: (1) (supercritical, $\lambda > \mu$) $\mathbb E(\tau_\theta) \sim c_1\sqrt\theta\,e^{c_2/\theta}$ and $\mathbb P\big(\tau_\theta > x\,c_1\sqrt\theta\,e^{c_2/\theta}\big) \to e^{-x}$ for every $x \ge 0$; (2) (subcritical, $\lambda < \mu$) with $\gamma$ the Euler constant, $\mathbb E(\tau_\theta) = \frac{\ln(a/\theta) + \ln\frac{\mu-\lambda}{\mu} + \ln\frac{\mu-\lambda}{\mu-\lambda+a} + \gamma}{\mu-\lambda} + o(1)$, and $(\mu-\lambda)\tau_\theta - \ln(a/\theta) - \ln\frac{\mu-\lambda}{\mu} - \ln\frac{\mu-\lambda}{\mu-\lambda+a}$ converges in law to the standard Gumbel distribution, $\mathbb P(\cdot \le x) \to e^{-e^{-x}}$; (3) (critical, $\lambda = \mu$) $\mathbb E(\tau_\theta) \sim (\pi/2)^{3/2}/\sqrt{\theta\mu}$.

## Expansion

For a birth–death chain the mean absorption time is an explicit series in the products $\pi_j = \prod_{i=0}^{j-1}\frac{\mu + \theta i}{\lambda}$. A Laplace-type approximation gives $\pi_j = (1 + j\theta/\mu)^{-1/2}\,e^{-W(j\theta)/\theta}(1 + o(1))$ uniformly for $j \le T/\theta$, with $W(x) = x - x\ln\frac{\mu+x}{\lambda} - \mu\ln\frac{\mu+x}{\mu}$; the minimum of $W$ at the carrying capacity produces $c_2$. In the supercritical case the process makes many excursions from the quasi-equilibrium level, each of expected length $\sim \sqrt{2\pi\theta/\lambda}/(\lambda-\mu)$, and each ends in extinction with probability $\sim \frac{(\lambda-\mu)\sqrt\mu}{\lambda^{3/2}}e^{-c_2/\theta}$, so the number of excursions is geometric and the rescaled time is exponential. In the subcritical case the process first follows the logistic ODE down to small sizes and then behaves like a linear subcritical process, whose extinction time from a large population is Gumbel.

## Sources

- Serik Sagitov, Altynay Shaimerdenova, "Extinction times for a birth-death process with weak competition", arXiv (2012); Lithuanian Mathematical Journal 53 (2013). Theorem 4.2 (Section 4). <https://doi.org/10.48550/arXiv.1209.5182>. Published version: Lithuanian Mathematical Journal 53(2) (2013), 220–234, <https://doi.org/10.1007/s10986-013-9204-x>; locators above refer to the arXiv version.
