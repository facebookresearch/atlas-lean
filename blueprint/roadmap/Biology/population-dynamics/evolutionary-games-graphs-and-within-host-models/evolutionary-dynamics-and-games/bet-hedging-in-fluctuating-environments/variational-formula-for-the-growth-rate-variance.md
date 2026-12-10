# Variational formula for the growth-rate variance

The growth-rate variance of a phenotype-switching population in a Markov environment is a quadratic form of the inverse generator of a non-reversible piecewise-deterministic Markov process. This page concerns how that quadratic form can be written as a supremum that involves only the adjoint and the symmetric part of the generator.

**Setting.** A population consists of phenotypes $x \in \mathcal{X}$ with sizes $N_x$. The environment $s(t)$ is an irreducible continuous-time Markov chain on a finite set $\mathcal{S}$ with jump rates $\kappa_{s|s'}$ from $s'$ to $s$; $\kappa_{s'} = \sum_{s \ne s'}\kappa_{s|s'}$ is the rate of leaving environment $s'$. Phenotype $x$ grows at rate $k(x|s)$ in environment $s$ and individuals switch phenotype blindly (independently of $s$), from $y$ to $x$ with rate $\pi(x|y)$, the switching chain being irreducible; $\pi_x = \sum_{y \ne x}\pi(y|x)$ is the rate of leaving phenotype $x$:

$$\dot N_x = k(x|s(t))N_x - \pi_x N_x + \sum_{y \ne x}\pi(x|y)N_y.$$

In terms of the fractions $\phi_x = N_x/N$ of the total $N = \sum_x N_x$, $(\phi, s)$ is a piecewise-deterministic Markov process: between environment jumps the fractions follow the flow $\dot\phi = v(\phi|s)$ with
$$v_x(\phi|s) = \Big(k(x|s)(1-\phi_x) - \sum_{y\ne x}k(y|s)\phi_y\Big)\phi_x - \pi_x\phi_x + \sum_{y\ne x}\pi(x|y)\phi_y.$$
Its generator $\mathcal{L}$ acts on functions $f = (f_s(\phi))_{s\in\mathcal{S}}$ by $(\mathcal{L}f)_s(\phi) = v(\phi|s)\cdot\nabla f_s(\phi) - \kappa_s f_s(\phi) + \sum_{s'\ne s}\kappa_{s'|s}f_{s'}(\phi)$, and $\mathbb{P} = (\mathbb{P}_s(\phi))_{s\in\mathcal{S}}$ is its stationary law. Write $(\mathbb{P}, f) = \sum_s\int d\phi\,\mathbb{P}_s(\phi)f_s(\phi)$ and $(f, g)_{\mathbb{P}} = \sum_s\int d\phi\,\mathbb{P}_s(\phi)f_s(\phi)g_s(\phi)$. On functions $f$ with $(\mathbb{P}, f) = 0$, $(-\mathcal{L})^{-1} = \int_0^\infty e^{\theta\mathcal{L}}\,d\theta$ is the inverse of $-\mathcal{L}$. The $\mathbb{P}$-adjoint $\mathcal{L}^\dagger$ of $\mathcal{L}$ is defined by $(\mathcal{L}f, g)_{\mathbb{P}} = (f, \mathcal{L}^\dagger g)_{\mathbb{P}}$, and $\mathcal{L}_{\mathrm{sym}} = \frac12(\mathcal{L} + \mathcal{L}^\dagger)$. For $h$ in the image of $\mathcal{L}_{\mathrm{sym}}$, $((-\mathcal{L}_{\mathrm{sym}})^{-1}h, h)_{\mathbb{P}}$ means $(g, h)_{\mathbb{P}}$ for any $g$ with $-\mathcal{L}_{\mathrm{sym}}g = h$; when $h$ is not in that image it is $+\infty$. The supremum below runs over continuous functions $a$ that vanish at infinity.

**Theorem.** For every mean-zero $f$, that is, $(\mathbb{P}, f) = 0$,
$$\tfrac12\big((-\mathcal{L})^{-1}f, f\big)_{\mathbb{P}} = \sup_a\Big\{(f, a)_{\mathbb{P}} - \tfrac12\big((-\mathcal{L}_{\mathrm{sym}})^{-1}\mathcal{L}^\dagger a,\ \mathcal{L}^\dagger a\big)_{\mathbb{P}}\Big\},$$
where $\mathcal{L}^\dagger$ is the $\mathbb{P}$-adjoint and $\mathcal{L}_{\mathrm{sym}}$ the symmetric (environment-jump) part.

## Proof sketch

The variational formula is the standard dual representation for non-reversible generators.

## Sources

- Jérémie Unterberger, "Exact Computation of Growth-Rate Variance in Randomly Fluctuating Environment", *Journal of Statistical Physics* 189 (2022), 37, <https://doi.org/10.1007/s10955-022-03002-5>. Preprint version: arXiv:2111.04167 (2021), Section 2, Theorem 2.2, <https://doi.org/10.48550/arXiv.2111.04167>.
