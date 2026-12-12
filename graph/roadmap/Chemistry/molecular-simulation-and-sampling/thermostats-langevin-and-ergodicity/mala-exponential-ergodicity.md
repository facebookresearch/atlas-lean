# Roberts-Tweedie Exponential Ergodicity of Langevin Algorithms

The overdamped Langevin diffusion for a target density is exponentially ergodic under a tail drift condition, but its unadjusted Euler discretization can be transient or biased, while the Metropolis-adjusted Langevin algorithm is exactly reversible and geometrically ergodic only for suitable tails.

Let $\pi$ be a probability density on $\mathbb{R}^d$ that is positive and $C^2$, and let $h > 0$.

1. (Diffusion) The Langevin diffusion $dX_t = \frac{1}{2}\nabla\log\pi(X_t)\,dt + dW_t$, assumed non-explosive, has $\pi$ as invariant density. If there exist $\delta \in (0,1)$, $c > 0$ and $R > 0$ such that $(1-\delta)|\nabla\log\pi(x)|^2 + \Delta\log\pi(x) \ge c$ for all $|x| \ge R$, then the diffusion is exponentially ergodic: there are $\rho \in (0,1)$ and $C(x) < \infty$ with $\|P^t(x,\cdot) - \pi\|_{TV} \le C(x)\rho^t$ for all $t \ge 0$ and $x$.
2. (Unadjusted algorithm) The chain $X_{n+1} = X_n + \frac{h}{2}\nabla\log\pi(X_n) + \sqrt{h}\,Z_{n+1}$ with i.i.d. $Z_n \sim N(0,I_d)$ need not have $\pi$ as invariant law. For $d = 1$ and $\pi$ standard Gaussian it has the invariant law $N(0, (1-h/4)^{-1})$ if $0 < h < 4$ and no invariant probability law if $h \ge 4$. For $d = 1$ and $\pi(x) \propto e^{-x^4/4}$ it is transient for every $h > 0$.
3. (MALA) The Metropolis-Hastings chain with proposal $Y = x + \frac{h}{2}\nabla\log\pi(x) + \sqrt{h}\,Z$ and acceptance probability $\min\left\{1, \frac{\pi(Y)q(Y,x)}{\pi(x)q(x,Y)}\right\}$, where $q(x,\cdot)$ is the $N(x + \frac{h}{2}\nabla\log\pi(x), hI_d)$ density, is reversible with respect to $\pi$. For $d = 1$ and $\pi(x) \propto \exp(-\kappa|x|^b)$ for $|x|$ large, with $\kappa > 0$ and $b > 0$: if $1 \le b < 2$ the MALA chain is geometrically ergodic for every $h > 0$; if $b > 2$ or $b < 1$ it is not geometrically ergodic for any $h > 0$.

## Context

Langevin-type samplers underlie both molecular Brownian dynamics and Bayesian computation. This theorem shows that discretizing a well-behaved diffusion can destroy ergodicity and that the Metropolis correction restores exactness but not necessarily geometric convergence, depending on the tails.

## Depends on

None.

## Proof depends on

None.

## Expansion

For the diffusion, with generator $\mathcal{L} = \frac{1}{2}\nabla\log\pi\cdot\nabla + \frac{1}{2}\Delta$, the function $W = \pi^{-\delta}$ satisfies $\mathcal{L}W = -\frac{\delta}{2}W\left[(1-\delta)|\nabla\log\pi|^2 + \Delta\log\pi\right]$, giving a drift condition outside a compact set; ellipticity yields minorization and the Meyn-Tweedie theory gives exponential ergodicity. The Gaussian example is an explicit AR(1) recursion $X_{n+1} = (1-h/2)X_n + \sqrt{h}Z_{n+1}$ with stationary variance $h/(1-(1-h/2)^2)$. Transience for the quartic target follows because the drift $-\frac{h}{2}X^3$ overshoots and $|X_{n+1}|$ grows like $|X_n|^3$ on an event of positive probability. For MALA, reversibility is the Metropolis-Hastings construction; geometric ergodicity for $1 \le b < 2$ uses a Lyapunov function $e^{s|x|}$, and its failure for $b > 2$ or $b < 1$ uses the criterion that the rejection probability tends to one, or the spectral gap closes, along sequences $|x| \to \infty$. Prerequisites include Foster-Lyapunov criteria for diffusions and chains, Metropolis-Hastings reversibility, and necessary conditions for geometric ergodicity.

## Sources

- [G. O. Roberts, R. L. Tweedie, Exponential convergence of Langevin distributions and their discrete approximations, Bernoulli 2 (1996) 341-363](https://doi.org/10.2307/3318418)
