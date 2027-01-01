# Optimal convergence rate of Hamiltonian Monte Carlo for strongly log-concave targets

Ideal Hamiltonian Monte Carlo with a fixed integration time of order one over the square root of the smoothness constant contracts synchronously coupled chains by a factor one minus order one over the condition number per step.

**Theorem (Chen–Vempala).** Let $\pi(x)\propto e^{-f(x)}$ on $\mathbb{R}^d$ with $f$ $m$-strongly convex and $L$-smooth, $\kappa=L/m$. Let $Q_T$ be the ideal HMC kernel: from $x$ draw $v\sim N(0,I_d)$ and move to the position at time $T$ of the exact flow $\dot x=v$, $\dot v=-\nabla f(x)$. For two solutions started at $x(0),y(0)$ with the same initial velocity and $0\le t\le1/(2\sqrt L)$,

$$
\|x(t)-y(t)\|^2\le\Bigl(1-\frac{m\,t^2}4\Bigr)\|x(0)-y(0)\|^2 .
$$

Consequently, with the deterministic integration time $T=1/(2\sqrt L)$, $W_2(\mu Q_T,\nu Q_T)^2\le(1-\tfrac1{16\kappa})W_2(\mu,\nu)^2$ for all $\mu,\nu$ with finite second moments, and the relaxation time of $Q_T$ is $O(\kappa)$; moreover there are $m$-strongly convex $L$-smooth $f$ for which the relaxation time with $T=O(1/\sqrt L)$ is $\Omega(\kappa)$.

The integration time here is fixed, not random or adaptive. Earlier analyses with other fixed times gave relaxation times $O(\kappa^2)$ and $O(\kappa^{3/2})$; with an approximate ODE solver the source also obtains $W_2$-accuracy $\varepsilon/\sqrt m$ after $O(\kappa\log(d/\varepsilon))$ steps.

## Expansion

Couple two ideal HMC chains synchronously with the same initial velocity and analyze the difference of positions along the flow through the linear ODE $\ddot z=-H(t)z$ with $mI\preceq H(t)\preceq LI$. Prove the contraction estimate for this ODE for $0\le t\le1/(2\sqrt L)$ by comparison with the scalar equation, and use it at the fixed time $T=1/(2\sqrt L)$. Take the infimum over couplings to obtain $W_2$ contraction, and iterate.

## Depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Wasserstein contraction of Markov kernels](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/wasserstein-contraction-of-markov-kernels.md)

## Sources

- Z. Chen and S. S. Vempala, *Optimal convergence rate of Hamiltonian Monte Carlo for strongly logconcave distributions*, Theory of Computing 18(9) (2022), 1–18, <https://doi.org/10.4086/toc.2022.v018a009>.
