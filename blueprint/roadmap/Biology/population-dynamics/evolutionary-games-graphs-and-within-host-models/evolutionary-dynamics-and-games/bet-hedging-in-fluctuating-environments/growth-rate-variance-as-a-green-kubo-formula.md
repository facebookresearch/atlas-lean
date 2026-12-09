# Growth-rate variance as a Green–Kubo formula

A phenotype-switching population grows in a randomly switching Markov environment, and its time-averaged growth rate fluctuates over any finite horizon. This page asks how large the asymptotic variance of that growth rate is, in terms of the generator of the underlying piecewise-deterministic Markov process.

**Setting.** A population consists of phenotypes $x \in \mathcal{X}$ with sizes $N_x$. The environment $s(t)$ is an irreducible continuous-time Markov chain on a finite set $\mathcal{S}$ with jump rates $\kappa_{s|s'}$ from $s'$ to $s$; $\kappa_{s'} = \sum_{s \ne s'}\kappa_{s|s'}$ is the rate of leaving environment $s'$. Phenotype $x$ grows at rate $k(x|s)$ in environment $s$ and individuals switch phenotype blindly (independently of $s$), from $y$ to $x$ with rate $\pi(x|y)$, the switching chain being irreducible; $\pi_x = \sum_{y \ne x}\pi(y|x)$ is the rate of leaving phenotype $x$:

$$\dot N_x = k(x|s(t))N_x - \pi_x N_x + \sum_{y \ne x}\pi(x|y)N_y.$$

In terms of the total $N = \sum_x N_x$ and fractions $\phi_x = N_x/N$, $\frac{d}{dt}\log N = f_{\mathrm{growth}}(\phi; s) := \sum_x k(x|s)\phi_x$, and $(\phi, s)$ is a piecewise-deterministic Markov process: between environment jumps the fractions follow the flow $\dot\phi = v(\phi|s)$ with
$$v_x(\phi|s) = \Big(k(x|s)(1-\phi_x) - \sum_{y\ne x}k(y|s)\phi_y\Big)\phi_x - \pi_x\phi_x + \sum_{y\ne x}\pi(x|y)\phi_y.$$
Its generator $\mathcal{L}$ acts on functions $f = (f_s(\phi))_{s\in\mathcal{S}}$ by $(\mathcal{L}f)_s(\phi) = v(\phi|s)\cdot\nabla f_s(\phi) - \kappa_s f_s(\phi) + \sum_{s'\ne s}\kappa_{s'|s}f_{s'}(\phi)$, and $\mathbb{P} = (\mathbb{P}_s(\phi))_{s\in\mathcal{S}}$ is its stationary law. Write $(\mathbb{P}, f) = \sum_s\int d\phi\,\mathbb{P}_s(\phi)f_s(\phi)$ and $(f, g)_{\mathbb{P}} = \sum_s\int d\phi\,\mathbb{P}_s(\phi)f_s(\phi)g_s(\phi)$. On functions $f$ with $(\mathbb{P}, f) = 0$, $(-\mathcal{L})^{-1} = \int_0^\infty e^{\theta\mathcal{L}}\,d\theta$ is the inverse of $-\mathcal{L}$. The Lyapunov exponent $\lambda = \lim_T \frac1T\log(N(T)/N(0)) = (\mathbb{P}, f_{\mathrm{growth}})$ is deterministic; the *asymptotic growth-rate variance* is $\mathrm{var}(\lambda) = \lim_T \frac1T\mathrm{Var}\log(N(T)/N(0))$.

**Theorem.** With $\delta f = f_{\mathrm{growth}} - \lambda$,
$$\mathrm{var}(\lambda) = 2\big((-\mathcal{L})^{-1}\delta f,\ \delta f\big)_{\mathbb{P}}.$$

## Proof sketch

$\log N(T) = \int_0^T f_{\mathrm{growth}}(\phi(t); s(t))\,dt$ is an additive functional of an ergodic Markov process, so its variance growth rate is given by the Green–Kubo formula $2\int_0^\infty \mathrm{Cov}_{\mathbb{P}}(\delta f(\Phi_0), \delta f(\Phi_t))\,dt = 2((-\mathcal{L})^{-1}\delta f, \delta f)_{\mathbb{P}}$, where $\Phi_t = (\phi(t), s(t))$.

## Sources

- Jérémie Unterberger, "Exact Computation of Growth-Rate Variance in Randomly Fluctuating Environment", *Journal of Statistical Physics* 189 (2022), 37, <https://doi.org/10.1007/s10955-022-03002-5>. Preprint version: arXiv:2111.04167 (2021), Section 2, Theorem 2.1, <https://doi.org/10.48550/arXiv.2111.04167>.
