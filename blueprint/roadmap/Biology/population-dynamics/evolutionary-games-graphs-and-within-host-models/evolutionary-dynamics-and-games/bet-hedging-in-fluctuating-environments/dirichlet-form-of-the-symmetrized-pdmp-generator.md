# Dirichlet form of the symmetrized PDMP generator

The variational formula for the growth-rate variance of a phenotype-switching population uses the symmetric part of the generator of a piecewise-deterministic Markov process. This page concerns the quadratic form of that symmetric part in the space weighted by the stationary law, and gives it explicitly.

**Setting.** A population consists of phenotypes $x \in \mathcal{X}$ with sizes $N_x$. The environment $s(t)$ is an irreducible continuous-time Markov chain on a finite set $\mathcal{S}$ with jump rates $\kappa_{s|s'}$ from $s'$ to $s$; $\kappa_{s'} = \sum_{s \ne s'}\kappa_{s|s'}$ is the rate of leaving environment $s'$. Phenotype $x$ grows at rate $k(x|s)$ in environment $s$ and individuals switch phenotype blindly (independently of $s$), from $y$ to $x$ with rate $\pi(x|y)$, the switching chain being irreducible; $\pi_x = \sum_{y \ne x}\pi(y|x)$ is the rate of leaving phenotype $x$:

$$\dot N_x = k(x|s(t))N_x - \pi_x N_x + \sum_{y \ne x}\pi(x|y)N_y.$$

In terms of the fractions $\phi_x = N_x/N$ of the total $N = \sum_x N_x$, $(\phi, s)$ is a piecewise-deterministic Markov process: between environment jumps the fractions follow the flow $\dot\phi = v(\phi|s)$ with
$$v_x(\phi|s) = \Big(k(x|s)(1-\phi_x) - \sum_{y\ne x}k(y|s)\phi_y\Big)\phi_x - \pi_x\phi_x + \sum_{y\ne x}\pi(x|y)\phi_y.$$
Its generator $\mathcal{L}$ acts on functions $f = (f_s(\phi))_{s\in\mathcal{S}}$ by $(\mathcal{L}f)_s(\phi) = v(\phi|s)\cdot\nabla f_s(\phi) - \kappa_s f_s(\phi) + \sum_{s'\ne s}\kappa_{s'|s}f_{s'}(\phi)$, and $\mathbb{P} = (\mathbb{P}_s(\phi))_{s\in\mathcal{S}}$ is its stationary law. Write $(f, g)_{\mathbb{P}} = \sum_s\int d\phi\,\mathbb{P}_s(\phi)f_s(\phi)g_s(\phi)$. The $\mathbb{P}$-adjoint $\mathcal{L}^\dagger$ of $\mathcal{L}$ is defined by $(\mathcal{L}f, g)_{\mathbb{P}} = (f, \mathcal{L}^\dagger g)_{\mathbb{P}}$, and $\mathcal{L}_{\mathrm{sym}} = \frac12(\mathcal{L} + \mathcal{L}^\dagger)$; its Dirichlet form is the quadratic form $f \mapsto (-\mathcal{L}_{\mathrm{sym}}f, f)_{\mathbb{P}}$.

**Lemma.** For the generator $\mathcal{L}$, $\mathcal{L}_{\mathrm{sym}}$ is the symmetric (environment-jump) part, whose Dirichlet form is $\frac12\int d\phi\sum_{s\ne s'}\kappa_{s|s'}\mathbb{P}_{s'}(\phi)(f_s(\phi) - f_{s'}(\phi))^2$ for every function $f = (f_s)_{s\in\mathcal{S}}$.

## Sources

- Jérémie Unterberger, "Exact Computation of Growth-Rate Variance in Randomly Fluctuating Environment", *Journal of Statistical Physics* 189 (2022), 37, <https://doi.org/10.1007/s10955-022-03002-5>. Preprint version: arXiv:2111.04167 (2021), Section 2, Lemma 2.1, <https://doi.org/10.48550/arXiv.2111.04167>.
