# Linear system for the end-of-sojourn means

This page concerns a linear reaction network whose rates are switched by a random Markov environment. It asks how the stationary mean of the network at the end of a sojourn of the environment in each state can be computed from the reaction rates and the generator of the environment.

**Setting.** Let $Z$ be a stationary, irreducible continuous-time Markov chain on a countable set $\mathcal Z$ with generator $\Lambda$ (entry $\Lambda(z',z)$ is the rate from $z$ to $z'$), stationary distribution $\pi$ ($\Lambda\pi = 0$) and exit rates $\Lambda_0(z) = -\Lambda(z,z) = \sum_{z'\ne z}\Lambda(z',z)$. Let $\tau_n$ be the jump times of $Z$, and let $Z_{[0,t]}$ be the path of $Z$ on $[0,t]$. A reaction network $X$ on $\mathbb{N}^d$ with $M$ reactions has propensities that are affine in $x$ given the environment, $f(x\mid z) = \Gamma(z)x + \gamma(z)$, where $\Gamma(z)x$ and $\gamma(z)$ are the propensities of the first-order and the zero-order reactions. With stoichiometric matrix $\mathcal N$ (the $d\times M$ matrix whose columns are the change vectors of the reactions) write $A(z) = -\mathcal N\Gamma(z)$ and $b(z) = \mathcal N\gamma(z)$, so that conditional on the environment $\frac{d}{dt}E[X_t] = b(Z_t) - A(Z_t)E[X_t]$ path-wise. Assume every $A(z)$ has only eigenvalues with non-negative real part, and the joint process is ergodic. The stationary distribution $\pi$ satisfies detailed balance when $\pi(z)\Lambda(z',z) = \pi(z')\Lambda(z,z')$ for all $z,z'\in\mathcal Z$. $\Lambda^{\top}$ is the transpose of $\Lambda$, so $(\Lambda^{\top}x)(z) = \sum_{z'\in\mathcal Z}\Lambda(z',z)\,x(z')$.

**Proposition (end-of-sojourn means).** Let $x(z)$ be the stationary mean of $X$ at the end of a sojourn of the environment in state $z$, i.e. $x(z) = E[\tilde Y_{2} \mid \tilde Z_1 = z]$ for the stationary version $(\tilde Y_n, \tilde Z_n)_n$ of the chain $(E[X(\tau_n)\mid Z_{[0,\tau_n]}], Z(\tau_n))_n$. Then the $x(z)$ solve the linear system

$$A(z)\,x(z) = \sum_{z'\in\mathcal Z}\Lambda(z,z')\frac{\pi(z')}{\pi(z)}\,x(z') + b(z), \qquad z \in \mathcal Z,$$

which reduces to $A(z)x(z) = (\Lambda^{\top}x)(z) + b(z)$ under detailed balance.

## Expansion

Within a sojourn in state $z$ the conditional mean $Y(t) = E[X(t)\mid Z_{[0,t]}]$ solves the linear ODE $\dot Y = b(z) - A(z)Y$, and the sojourn length is exponential with rate $\Lambda_0(z)$. Integrating against this exponential law (using $E[e^{-AT}] = \mu(\mu I + A)^{-1}$ for $T \sim \mathrm{Exp}(\mu)$, valid because the eigenvalues of $A$ have non-negative real part) expresses the expected end value of $Y$ over a sojourn linearly in the start value. Stationarity of the embedded chain with weights $\tilde\pi = \pi\Lambda_0$ turns these into the linear recursion for $x(z)$.

## Sources

- M. Sinzger-D'Angelo, S. Startceva, H. Koeppl, "Bye bye, linearity, bye: quantification of the mean for linear CRNs in a random environment", Journal of Mathematical Biology (2023), Proposition 2, Eqs. (10)–(11), <https://doi.org/10.1007/s00285-023-01973-x>, PMCID PMC10423146.
