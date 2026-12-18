# Optimal Scaling of Hybrid Monte Carlo: Step Size d^{-1/4}

For hybrid Monte Carlo on high-dimensional product targets with leapfrog integration over a fixed time, the acceptance probability has a nondegenerate limit exactly when the step size scales like $d^{-1/4}$, and the asymptotic efficiency is maximized at acceptance rate about $0.651$.

Let $V \in C^4(\mathbb{R})$ with $V''$, $V'''$ and $V''''$ bounded and $\int_{\mathbb{R}} e^{-V(x)}dx < \infty$. For $d \ge 1$ let $\Pi_d(x) \propto \prod_{i=1}^d e^{-V(x_i)}$ on $\mathbb{R}^d$ and $H_d(x,p) = \sum_{i=1}^d \left(V(x_i) + \frac{1}{2}p_i^2\right)$. Fix an integration time $T > 0$. One HMC step from $x$ draws $p \sim N(0,I_d)$, applies $\lfloor T/h\rfloor$ leapfrog steps of size $h > 0$ for $H_d$ to obtain $(x^*, p^*)$, and accepts $x^*$ with probability $a_d(x,p) = \min\{1, e^{-\Delta H_d}\}$, $\Delta H_d = H_d(x^*,p^*) - H_d(x,p)$. Let $\Sigma(T) \in [0,\infty)$ be the stationary variance of $\lim_{h\to 0}h^{-2}\left(H_1(\Psi_h^{\lfloor T/h\rfloor}(x,p)) - H_1(x,p)\right)$ for one coordinate, where $\Psi_h$ is the one-dimensional leapfrog map and $(x,p)$ has density proportional to $e^{-H_1}$, and assume $\Sigma(T) > 0$.

1. If $h = \ell d^{-1/4}$ with $\ell > 0$ and $x \sim \Pi_d$, then as $d\to\infty$

    $$
    \mathbb{E}\left[a_d(x,p)\right] \to a(\ell) = 2\,\Phi\!\left(-\frac{\ell^2\sqrt{\Sigma(T)}}{2}\right),
    $$

    where $\Phi$ is the standard normal distribution function. If instead $h = \ell d^{-\alpha}$, the limit is $0$ for $0 \le \alpha < 1/4$ and $1$ for $\alpha > 1/4$.

2. With cost per proposal proportional to the number $\lfloor T/h \rfloor$ of leapfrog steps, the asymptotic efficiency is proportional to $\mathrm{eff}(\ell) = \ell\, a(\ell)$. It has a unique maximizer $\ell^* > 0$, and $a(\ell^*) = 2\Phi(-u^*) \approx 0.651$, where $u^* \approx 0.4515$ is the unique positive root of $\Phi(-u) = 2u\,\varphi(u)$ with $\varphi = \Phi'$; this value does not depend on $V$ or $T$.

## Context

HMC is the dominant gradient-based Markov chain Monte Carlo method in statistics and is used for molecular sampling. The result shows that its cost per effective sample grows only like $d^{1/4}$, better than random-walk Metropolis and MALA, and gives a target acceptance rate for tuning.

## Depends on

None.

## Proof depends on

None.

## Expansion

For a single coordinate, the leapfrog energy error over fixed time $T$ has an expansion $h^2\,\mathcal{E}(x,p) + O(h^3)$ with bounds uniform in moments, using the derivative bounds on $V$. Summing $d$ independent coordinates at stationarity, a Lindeberg central limit theorem gives $\Delta H_d \Rightarrow N(m, s^2)$ with $s^2 = \ell^4\Sigma(T)$ when $h = \ell d^{-1/4}$. The identity $\mathbb{E}[e^{-\Delta H_d}] = 1$, from volume preservation and reversibility of leapfrog, forces $m = s^2/2$, and for $\Delta H \sim N(s^2/2, s^2)$ one computes $\mathbb{E}\min\{1, e^{-\Delta H}\} = 2\Phi(-s/2)$. For other exponents the variance tends to $0$ or $\infty$. The optimization substitutes $u = \ell^2\sqrt{\Sigma}/2$ and maximizes $\sqrt{u}\,\Phi(-u)$. Prerequisites include backward error analysis of the leapfrog method with uniform bounds, the Lindeberg-Feller theorem, and dominated convergence for the acceptance probability.

## Sources

- [A. Beskos, N. Pillai, G. Roberts, J.-M. Sanz-Serna, A. Stuart, Optimal tuning of the hybrid Monte Carlo algorithm, Bernoulli 19 (2013) 1501-1534](https://doi.org/10.3150/12-BEJ414)
