# Two-state formula for the growth-rate variance

With two phenotypes and two environments, the stationary law of the phenotype fraction of a blindly switching population is known explicitly. This page asks how the asymptotic growth-rate variance of such a population can then be written as a closed-form integral over the support of that stationary law.

**Setting.** A population consists of phenotypes $x \in \mathcal{X}$ with sizes $N_x$. The environment $s(t)$ is an irreducible continuous-time Markov chain on a finite set $\mathcal{S}$ with jump rates $\kappa_{s|s'}$ from $s'$ to $s$; $\kappa_{s'} = \sum_{s \ne s'}\kappa_{s|s'}$ is the rate of leaving environment $s'$. Phenotype $x$ grows at rate $k(x|s)$ in environment $s$ and individuals switch phenotype blindly (independently of $s$), from $y$ to $x$ with rate $\pi(x|y)$, the switching chain being irreducible; $\pi_x = \sum_{y \ne x}\pi(y|x)$ is the rate of leaving phenotype $x$:

$$\dot N_x = k(x|s(t))N_x - \pi_x N_x + \sum_{y \ne x}\pi(x|y)N_y.$$

In terms of the total $N = \sum_x N_x$ and fractions $\phi_x = N_x/N$, $\frac{d}{dt}\log N = f_{\mathrm{growth}}(\phi; s) := \sum_x k(x|s)\phi_x$, and $(\phi, s)$ is a piecewise-deterministic Markov process with generator $\mathcal{L}$, acting on functions $u = (u_s(\phi))_{s\in\mathcal{S}}$ by $(\mathcal{L}u)_s(\phi) = v(\phi|s)\cdot\nabla u_s(\phi) - \kappa_s u_s(\phi) + \sum_{s'\ne s}\kappa_{s'|s}u_{s'}(\phi)$ (flow $\dot\phi = v(\phi|s)$ between environment jumps), and stationary law $\mathbb{P}$. The Lyapunov exponent $\lambda = \lim_T \frac1T\log(N(T)/N(0)) = (\mathbb{P}, f_{\mathrm{growth}})$ is deterministic; the *asymptotic growth-rate variance* is $\mathrm{var}(\lambda) = \lim_T \frac1T\mathrm{Var}\log(N(T)/N(0))$.

Now take two phenotypes and two environments, $\mathcal{X} = \mathcal{S} = \{1, 2\}$. Let $\phi = \phi_1$ (so $\phi_2 = 1 - \phi$), $\Delta_s = k(1|s) - k(2|s)$ with $\Delta_1 > 0 > \Delta_2$ (phenotype $s$ is fitter in environment $s$), and $v_s(\phi) = \Delta_s\phi(1-\phi) - \pi_1\phi + \pi_2(1-\phi)$, where $\pi_1 = \pi(2|1)$ and $\pi_2 = \pi(1|2)$; in environment $s$ the fraction follows $\dot\phi = v_s(\phi)$. Let $\phi_1^+$ be the largest root of $v_1 = 0$ and $\phi_2^+$ the smallest root of $v_2 = 0$, the stable fixed points of the two flows. Assume, as the source takes from Hufton, Lin and Galla without proving it, that the stationary densities $\mathbb{P}_1, \mathbb{P}_2$ are supported on $(\phi_2^+, \phi_1^+)$, the interval between the stable fixed points of the two flows, and satisfy $v_1\mathbb{P}_1 + v_2\mathbb{P}_2 = 0$. For $s = 1, 2$ write $\delta f_s(\phi) = f_{\mathrm{growth}}(\phi; s) - \lambda = k(1|s)\phi + k(2|s)(1-\phi) - \lambda$.

**Theorem.** With
$$I(\phi) = \int_{\phi_2^+}^{\phi}\big(\mathbb{P}_1\,\delta f_1 + \mathbb{P}_2\,\delta f_2\big)(\phi')\,d\phi', \qquad q(\phi) = \frac{(v_1\mathbb{P}_1)^2(\phi)}{\kappa_1\mathbb{P}_1(\phi) + \kappa_2\mathbb{P}_2(\phi)},$$
where $\kappa_1 = \kappa_{2|1}$ and $\kappa_2 = \kappa_{1|2}$ are the rates of leaving environments $1$ and $2$, the asymptotic growth-rate variance is
$$\mathrm{var}(\lambda) = \int_{\phi_2^+}^{\phi_1^+} \frac{I(\phi)^2}{q(\phi)}\,d\phi.$$

## Proof sketch

In the two-state case the Poisson equation $-\mathcal{L}u = \delta f$ reduces, using $v_1\mathbb{P}_1 = -v_2\mathbb{P}_2$, to a first-order ODE for $u_1 - u_2$ that integrates explicitly, giving the closed form; this quantifies the risk (fluctuation) side of the trade-off between mean fitness $\lambda$ and its variance in bet-hedging strategies.

## Sources

- Jérémie Unterberger, "Exact Computation of Growth-Rate Variance in Randomly Fluctuating Environment", *Journal of Statistical Physics* 189 (2022), 37, <https://doi.org/10.1007/s10955-022-03002-5>. Preprint version: arXiv:2111.04167 (2021), Section 3, Theorem 3.1, and Section 3 before (39) for the support and the vanishing current, which it cites from Hufton, Lin and Galla, <https://doi.org/10.48550/arXiv.2111.04167>.
- P. Hufton, Y. T. Lin and T. Galla, "Phenotypic switching of populations of cells in a stochastic environment", *Journal of Statistical Mechanics: Theory and Experiment* (2018), 023501, the stationary distribution of the two-state model.
