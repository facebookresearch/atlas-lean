# Protected polymorphism from mutual invasion

Two morphs of one species live in a stochastic patchy environment and differ only in how they split their time among the patches. This page asks what the joint long-run behaviour of the two morphs is when each one can invade the other while rare.

A population lives in $n$ patches. Patch $i$ has intrinsic growth rate $\mu_i$ and strength of intraspecific competition $\kappa_i > 0$, and the patch noise is a Brownian motion with covariance matrix $\Sigma = (\sigma_{ij})$. Write $\mu = (\mu_1,\dots,\mu_n)$ and $x\cdot y = \sum_i x_i y_i$ for the Euclidean inner product. A **patch-selection strategy** is a probability vector $\alpha \in \Delta_n$, the fraction of time spent in each patch, where $\Delta_n = \{\alpha \in [0,\infty)^n : \sum_i \alpha_i = 1\}$. Write $\langle \alpha,\beta\rangle_\kappa = \sum_i \kappa_i\alpha_i\beta_i$. Two morphs with strategies $\alpha$ and $\beta$ and abundances $X_t, Y_t$ obey

$$
\begin{aligned}
dX_t &= X_t\big(\mu\cdot\alpha - \langle\alpha,\alpha\rangle_\kappa X_t - \langle\alpha,\beta\rangle_\kappa Y_t\big)\,dt + X_t\sqrt{\alpha\cdot\Sigma\alpha}\;dU_t,\\
dY_t &= Y_t\big(\mu\cdot\beta - \langle\alpha,\beta\rangle_\kappa X_t - \langle\beta,\beta\rangle_\kappa Y_t\big)\,dt + Y_t\sqrt{\beta\cdot\Sigma\beta}\;dV_t,
\end{aligned}
$$

where $U,V$ are standard Brownian motions built from the common patch noise, with $d[U,V]_t = \frac{\alpha\cdot\Sigma\beta}{\sqrt{\alpha\cdot\Sigma\alpha}\sqrt{\beta\cdot\Sigma\beta}}\,dt$. Alone, morph $\alpha$ is a stochastic logistic diffusion that persists with a Gamma stationary law iff $\alpha\cdot(\mu - \Sigma\alpha/2) > 0$.

**Nondegeneracy.** As in the source, which does not consider the degenerate case, the system is assumed nondegenerate throughout: $U \neq V$, that is, $\frac{\alpha\cdot\Sigma\beta}{\sqrt{\alpha\cdot\Sigma\alpha}\sqrt{\beta\cdot\Sigma\beta}} < 1$, so the two morphs are not driven by one and the same Brownian motion. When $\Sigma$ is nonsingular, the Cauchy–Schwarz inequality shows that this holds whenever $\alpha \neq \beta$.

A stationary distribution of $(X,Y)$ on $(0,\infty)^2$ is a probability measure $\pi$ on $(0,\infty)^2$ such that $(X_0,Y_0) \sim \pi$ implies $(X_t,Y_t) \sim \pi$ for all $t \ge 0$; it is absolutely continuous when it has a density with respect to Lebesgue measure. The $\pi$-average of a function $f$ is $\int f(x,y)\,\pi(dx,dy)$, and the time average of $f$ up to time $t$ is $\frac1t\int_0^t f(X_s,Y_s)\,ds$.

**Invasion rate.** If $\alpha\cdot(\mu - \Sigma\alpha/2) > 0$, the per-capita growth rate of a rare $\beta$-morph against the resident $\alpha$-morph at stationarity is

$$
\mathcal I(\alpha,\beta) = \beta\cdot\Big(\mu - \frac{\Sigma\beta}{2}\Big) - \frac{\langle\alpha,\beta\rangle_\kappa}{\langle\alpha,\alpha\rangle_\kappa}\;\alpha\cdot\Big(\mu - \frac{\Sigma\alpha}{2}\Big),
$$

and $\mathcal I(\alpha,\beta) = \beta\cdot(\mu - \Sigma\beta/2)$ if the resident goes extinct. $\mathcal I(\beta,\alpha)$ is the same quantity with the roles of $\alpha$ and $\beta$ exchanged: the growth rate of a rare $\alpha$-morph against a resident $\beta$-morph.

**Theorem.** (Protected polymorphism.) If $\mathcal I(\alpha,\beta) > 0$ and $\mathcal I(\beta,\alpha) > 0$, there is a unique stationary distribution $\pi$ on $(0,\infty)^2$, absolutely continuous, and time averages of every bounded measurable function of $(X_t,Y_t)$ converge almost surely to their $\pi$-averages.

## Expansion

The resident alone is the logistic diffusion $dZ = Z(\mu - \kappa Z)dt + \sigma Z dW$ with explicit solution and Gamma stationary density with shape $2\mu/\sigma^2 - 1$ and scale $\sigma^2/(2\kappa)$, so $\mathbb{E}_{\rho}[Z] = (\mu - \sigma^2/2)/\kappa$. A rare invader grows like $\exp(\int(\mu\cdot\beta - \langle\alpha,\beta\rangle_\kappa \bar X_s)\,ds - \tfrac12(\beta\cdot\Sigma\beta)t)$, and the ergodic theorem replaces $\bar X_s$ by its stationary mean, giving $\mathcal I$. The coexistence statement follows from comparison with the partially linearized system and from stochastic persistence theory for Kolmogorov SDEs.

## Sources

- Steven N. Evans, Alexandru Hening, Sebastian J. Schreiber, "Protected polymorphisms and evolutionary stability of patch-selection strategies in stochastic environments", arXiv (2014); Journal of Mathematical Biology (2015). Section 4 (Theorem 4.2). <https://doi.org/10.48550/arXiv.1404.6759>. Published version: Journal of Mathematical Biology 71(2) (2015), 325–359, <https://doi.org/10.1007/s00285-014-0824-5>; locators above refer to the arXiv version.
