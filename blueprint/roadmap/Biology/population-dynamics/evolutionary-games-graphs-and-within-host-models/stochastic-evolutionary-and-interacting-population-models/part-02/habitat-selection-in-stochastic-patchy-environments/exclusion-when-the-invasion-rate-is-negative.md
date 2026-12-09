# Exclusion when the invasion rate is negative

Two morphs of one species live in a stochastic patchy environment and differ only in how they split their time among the patches. This page asks what happens in the long run to a morph whose invasion rate against an established resident morph is negative.

A population lives in $n$ patches. Patch $i$ has intrinsic growth rate $\mu_i$ and strength of intraspecific competition $\kappa_i > 0$, and the patch noise is a Brownian motion with covariance matrix $\Sigma = (\sigma_{ij})$. Write $\mu = (\mu_1,\dots,\mu_n)$ and $x\cdot y = \sum_i x_i y_i$ for the Euclidean inner product. A **patch-selection strategy** is a probability vector $\alpha \in \Delta_n$, the fraction of time spent in each patch, where $\Delta_n = \{\alpha \in [0,\infty)^n : \sum_i \alpha_i = 1\}$. Write $\langle \alpha,\beta\rangle_\kappa = \sum_i \kappa_i\alpha_i\beta_i$. Two morphs with strategies $\alpha$ and $\beta$ and abundances $X_t, Y_t$ obey

$$
\begin{aligned}
dX_t &= X_t\big(\mu\cdot\alpha - \langle\alpha,\alpha\rangle_\kappa X_t - \langle\alpha,\beta\rangle_\kappa Y_t\big)\,dt + X_t\sqrt{\alpha\cdot\Sigma\alpha}\;dU_t,\\
dY_t &= Y_t\big(\mu\cdot\beta - \langle\alpha,\beta\rangle_\kappa X_t - \langle\beta,\beta\rangle_\kappa Y_t\big)\,dt + Y_t\sqrt{\beta\cdot\Sigma\beta}\;dV_t,
\end{aligned}
$$

where $U,V$ are standard Brownian motions built from the common patch noise, with $d[U,V]_t = \frac{\alpha\cdot\Sigma\beta}{\sqrt{\alpha\cdot\Sigma\alpha}\sqrt{\beta\cdot\Sigma\beta}}\,dt$. $P^{(x,y)}$ denotes the law of $(X,Y)$ started at $(X_0,Y_0) = (x,y)$.

The $\alpha$-morph is the resident. Alone, morph $\alpha$ is a stochastic logistic diffusion $d\bar X_t = \bar X_t(\alpha\cdot\mu - \langle\alpha,\alpha\rangle_\kappa \bar X_t)\,dt + \bar X_t\sqrt{\alpha\cdot\Sigma\alpha}\,dW_t$ that persists with a Gamma stationary law iff $\alpha\cdot(\mu - \Sigma\alpha/2) > 0$. In that case $\rho_\alpha$ denotes its unique stationary distribution on $(0,\infty)$, the Gamma law with shape $k = 2\alpha\cdot\mu/(\alpha\cdot\Sigma\alpha) - 1$ and scale $\theta = \alpha\cdot\Sigma\alpha/(2\langle\alpha,\alpha\rangle_\kappa)$. $\delta_0$ is the point mass at $0$.

**Invasion rate.** If $\alpha\cdot(\mu - \Sigma\alpha/2) > 0$, the per-capita growth rate of a rare $\beta$-morph against the resident at stationarity is

$$
\mathcal I(\alpha,\beta) = \beta\cdot\Big(\mu - \frac{\Sigma\beta}{2}\Big) - \frac{\langle\alpha,\beta\rangle_\kappa}{\langle\alpha,\alpha\rangle_\kappa}\;\alpha\cdot\Big(\mu - \frac{\Sigma\alpha}{2}\Big).
$$

**Theorem.** (Exclusion.) If $\alpha\cdot(\mu - \Sigma\alpha/2) > 0$ and $\mathcal I(\alpha,\beta) < 0$, then for every initial condition $(x,y) \in (0,\infty)^2$ the time-averaged laws $\frac1t\int_0^t P^{(x,y)}\{(X_s,Y_s) \in \cdot\}\,ds$ converge weakly as $t \to \infty$ to $\rho_{\alpha}\otimes\delta_0$, where $\rho_\alpha$ is the resident's stationary law: the $\beta$-morph is displaced.

## Expansion

The resident alone is the logistic diffusion $dZ = Z(\mu - \kappa Z)dt + \sigma Z dW$ with explicit solution and Gamma stationary density with shape $2\mu/\sigma^2 - 1$ and scale $\sigma^2/(2\kappa)$, so $\mathbb{E}_{\rho}[Z] = (\mu - \sigma^2/2)/\kappa$. A rare invader grows like $\exp(\int(\mu\cdot\beta - \langle\alpha,\beta\rangle_\kappa \bar X_s)\,ds - \tfrac12(\beta\cdot\Sigma\beta)t)$, and the ergodic theorem replaces $\bar X_s$ by its stationary mean, giving $\mathcal I$. The exclusion statement follows from comparison with the partially linearized system.

## Sources

- Steven N. Evans, Alexandru Hening, Sebastian J. Schreiber, "Protected polymorphisms and evolutionary stability of patch-selection strategies in stochastic environments", arXiv (2014); Journal of Mathematical Biology (2015). Section 4 (Theorem 4.1). <https://doi.org/10.48550/arXiv.1404.6759>. Published version: Journal of Mathematical Biology 71(2) (2015), 325–359, <https://doi.org/10.1007/s00285-014-0824-5>; locators above refer to the arXiv version.
