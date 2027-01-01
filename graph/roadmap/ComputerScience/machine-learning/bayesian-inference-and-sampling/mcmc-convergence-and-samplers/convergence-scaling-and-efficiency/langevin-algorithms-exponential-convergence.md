# Roberts-Tweedie theorem: exponential convergence of Langevin algorithms

The Langevin diffusion converges exponentially under tail conditions, its unadjusted discretization can be transient for light-tailed targets, and the Metropolis-adjusted version is geometrically ergodic only for intermediate tails.

**Theorem (Roberts–Tweedie).** Let $\pi(x)\propto e^{-U(x)}$ on $\mathbb{R}^d$ with $U$ continuously differentiable. For step size $h>0$ the unadjusted Langevin algorithm (ULA) is the chain $X_{k+1}=X_k-h\nabla U(X_k)+\sqrt{2h}\,\xi_{k+1}$ with $\xi_k$ i.i.d. $N(0,I_d)$, and MALA adds a Metropolis–Hastings correction to the ULA proposal. In dimension $d=1$, for $\pi(x)\propto\exp(-|x|^\beta)$ outside a compact set:

1. If $\beta>2$, ULA is transient for every $h>0$, and MALA is not geometrically ergodic.
2. If $1\le\beta<2$, MALA is geometrically ergodic for every $h>0$; for $\beta=2$ it is geometrically ergodic for $h$ small enough.
3. If $0<\beta<1$, MALA is not geometrically ergodic.

Moreover, the Langevin diffusion $dL_t=-\nabla U(L_t)dt+\sqrt2\,dB_t$ is exponentially ergodic when $\liminf_{|x|\to\infty}|\nabla U(x)|>0$, and is not exponentially ergodic when $\nabla U(x)\to0$ as $|x|\to\infty$.

The light-tail failure comes from overshooting: when $|\nabla U(x)|$ grows faster than linearly, a single Euler step from a large $|x|$ lands even further out with high probability.

## Expansion

State drift and minorization criteria for geometric ergodicity, and transience criteria for chains on $\mathbb{R}$. For ULA with $\beta>2$, show $|X_{k+1}|\ge2|X_k|$ with probability tending to one as $|X_k|\to\infty$, which yields transience. For MALA, analyze the acceptance probability at large $|x|$ in each regime and construct Lyapunov functions $V(x)=e^{s|x|}$ when $1\le\beta\le2$. For the diffusion, verify a drift condition for its generator under the gradient condition and obtain the converse from vanishing drift.

## Depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)

## Proof depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)
- [Meyn–Tweedie geometric ergodicity theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/meyn-tweedie-geometric-ergodicity.md)

## Sources

- G. O. Roberts and R. L. Tweedie, *Exponential convergence of Langevin distributions and their discrete approximations*, Bernoulli 2(4) (1996), 341–363, Sections 2–4, <https://doi.org/10.2307/3318418>.
