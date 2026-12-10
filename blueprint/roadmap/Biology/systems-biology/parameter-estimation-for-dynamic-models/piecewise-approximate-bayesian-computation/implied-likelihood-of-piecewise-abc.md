# Implied likelihood of piecewise ABC

This page is about piecewise ABC (PW-ABC) for a discretely observed Markov model. In PW-ABC, each one-transition factor is sampled by ABC with an $L_p$ ball of radius $\varepsilon$ around a single observation. It asks which approximation to the likelihood PW-ABC targets.

**Setting.** Let $\theta$ have prior density $\pi(\theta)$ and let $x = (x_1,\dots,x_n)$, $x_i = x(t_i)$, be observations of a Markov process with transition densities $\pi(x_i \mid x_{i-1},\theta)$. Ignoring the contribution of $x_1$, the likelihood is $\pi(x \mid \theta) = \prod_{i=2}^n \pi(x_i \mid x_{i-1}, \theta)$. For $i = 2,\dots,n$ let

$$\varphi_i(\theta) = \frac{\pi(x_i \mid x_{i-1},\theta)\,\pi(\theta)}{\int \pi(x_i \mid x_{i-1},\vartheta)\,\pi(\vartheta)\,d\vartheta},$$

the posterior given one transition started at $x_{i-1}$. Let $\|\cdot\|_p$ be the $L_p$-norm. For $z$ of dimension $u$, let $K_{\varepsilon,p}(z) = V^{-1}\,\mathbb 1\{\|z\|_p \le \varepsilon\}$, where $\mathbb 1$ is the indicator function and $V$ depends on $u$, $\varepsilon$ and $p$ and is chosen so that $\int K_{\varepsilon,p}(z)\,dz = 1$ (a sum in the discrete case). For each $i$, PW-ABC draws $\theta^* \sim \pi$, simulates $y_i \sim \pi(\cdot \mid x_{i-1},\theta^*)$ and accepts $\theta^*$ if $\|y_i - x_i\|_p \le \varepsilon$. The accepted draws sample an ABC approximation $\varphi_i^{\varepsilon}$ of $\varphi_i$, and PW-ABC targets the posterior proportional to $\pi(\theta)^{2-n}\prod_{i=2}^n \varphi_i^{\varepsilon}(\theta)$. With $u$ the dimension of $x_i$, the average of the transition density over the ball of radius $\varepsilon$ around $x_i$ is $\int K_{\varepsilon,p}(y_i - x_i)\,\pi(y_i \mid x_{i-1},\theta)\,dy_i$. The PW-ABC likelihood is the function of $\theta$ that replaces $\pi(x \mid \theta)$ in the posterior that PW-ABC targets.

**Proposition.** With an $L_p$ ball of radius $\varepsilon$ in each factor, PW-ABC replaces each transition density by its average over a ball around $x_i$; the PW-ABC likelihood is the product of these per-transition averages.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2.4, Eq. (26), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
