# Implied likelihood of standard ABC

This page is about standard ABC for a discretely observed Markov model. In this scheme, a simulated data set is accepted when it lies within an $L_p$ ball of radius $\varepsilon$ around the observed data. It asks which approximation to the likelihood this ABC scheme targets.

**Setting.** Let $\theta$ have prior density $\pi(\theta)$ and let $x = (x_1,\dots,x_n)$, $x_i = x(t_i)$, be observations of a Markov process with transition densities $\pi(x_i \mid x_{i-1},\theta)$. Ignoring the contribution of $x_1$, the likelihood is $\pi(x \mid \theta) = \prod_{i=2}^n \pi(x_i \mid x_{i-1}, \theta)$, the density of the data given $\theta$. Let $\|\cdot\|_p$ be the $L_p$-norm. For $z$ of dimension $u$, let $K_{\varepsilon,p}(z) = V^{-1}\,\mathbb 1\{\|z\|_p \le \varepsilon\}$, where $\mathbb 1$ is the indicator function and $V$ depends on $u$, $\varepsilon$ and $p$ and is chosen so that $\int K_{\varepsilon,p}(z)\,dz = 1$ (a sum in the discrete case). The joint data space is the space of the full data vector $x$, and $u$ is the dimension of $x$. The average of the likelihood over the ball of radius $\varepsilon$ around $x$ in this space is $\int K_{\varepsilon,p}(y - x)\,\pi(y \mid \theta)\,dy$. Standard ABC draws $\theta^* \sim \pi$, simulates a full data set $y \sim \pi(\cdot \mid \theta^*)$ and accepts $\theta^*$ if $\|y - x\|_p \le \varepsilon$. The implied likelihood of the method is the function of $\theta$ that replaces $\pi(x \mid \theta)$ in the posterior that the method targets.

**Proposition.** Standard ABC with an $L_p$ ball of radius $\varepsilon$ replaces the likelihood by its average over one ball in the joint data space.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2.4, Eq. (25), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
