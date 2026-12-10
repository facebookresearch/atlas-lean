# Extinction time from a fixed initial size

This page concerns a birth–death process with a small competition rate that starts from a fixed number of individuals. It asks how its extinction time behaves as the competition rate tends to zero, compared with the extinction time of the linear birth–death process without competition.

Let $X_\theta$ be the birth–death process on $\{0,1,2,\dots\}$ with birth rate $i\lambda$ and death rate $i\mu + i(i-1)\theta$ in state $i$: each individual reproduces at rate $\lambda$, dies of natural causes at rate $\mu$, and each ordered pair of individuals produces a competitive death at rate $\theta > 0$. The quadratic death term makes extinction certain; let $\tau_\theta$ be the extinction time and $\tau_0$ that of the linear process ($\theta = 0$), the birth–death process $X_0$ with birth rate $i\lambda$ and death rate $i\mu$ in state $i$. The initial size $m$ is a fixed positive integer.

To couple $X_\theta$ with the linear process is to build both on one probability space as a bivariate Markov process started at $(m,m)$. While the two components are equal, they jump together, except that a competitive death (rate $\theta i(i-1)$ in state $(i,i)$) moves only the first component. Once they differ, each component jumps with the rates of its own process. Each component has the law of its process, and $X_\theta(t) \le X_0(t)$ for all $t \ge 0$. Here $\mathbb P$ is the probability for this coupled process, $\{\tau_0 = \infty\}$ is the event that the linear process survives forever, and $x \ge 0$ is a real number. Define

$$c_1 = \frac{\lambda}{(\lambda-\mu)^2}\sqrt{\frac{2\pi}{\mu}}, \qquad c_2 = \lambda - \mu - \mu\ln\frac{\lambda}{\mu} \qquad (\lambda > \mu).$$

**Theorem.** Let $X_\theta(0) = m$ be fixed and couple $X_\theta$ with the linear process. As $\theta \to 0$: (1) if $\lambda \le \mu$, then $\tau_\theta \to \tau_0$ almost surely; (2) if $\lambda > \mu$, then $\tau_\theta \to \tau_0$ almost surely on $\{\tau_0 < \infty\}$, while on the survival event $\{\tau_0 = \infty\}$, for every $x \ge 0$, $\mathbb P\big(\tau_\theta > x\,c_1\sqrt\theta\,e^{c_2/\theta} \,\big|\, \tau_0 = \infty\big) \to e^{-x}$.

## Expansion

For a birth–death chain the mean absorption time is an explicit series in the products $\pi_j = \prod_{i=0}^{j-1}\frac{\mu + \theta i}{\lambda}$. A Laplace-type approximation gives $\pi_j = (1 + j\theta/\mu)^{-1/2}\,e^{-W(j\theta)/\theta}(1 + o(1))$ uniformly for $j \le T/\theta$, with $W(x) = x - x\ln\frac{\mu+x}{\lambda} - \mu\ln\frac{\mu+x}{\mu}$; the minimum of $W$ at the carrying capacity produces $c_2$. In the supercritical case the process makes many excursions from the quasi-equilibrium level, each of expected length $\sim \sqrt{2\pi\theta/\lambda}/(\lambda-\mu)$, and each ends in extinction with probability $\sim \frac{(\lambda-\mu)\sqrt\mu}{\lambda^{3/2}}e^{-c_2/\theta}$, so the number of excursions is geometric and the rescaled time is exponential.

## Sources

- Serik Sagitov, Altynay Shaimerdenova, "Extinction times for a birth-death process with weak competition", arXiv (2012); Lithuanian Mathematical Journal 53 (2013). Theorem 4.1 (Section 4). <https://doi.org/10.48550/arXiv.1209.5182>. Published version: Lithuanian Mathematical Journal 53(2) (2013), 220–234, <https://doi.org/10.1007/s10986-013-9204-x>; locators above refer to the arXiv version.
