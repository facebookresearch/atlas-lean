# Helmholtz decomposition of steady-state flow

This page is about the drift of a Langevin system that has a non-equilibrium steady-state density. It asks how that drift can be written in terms of the surprisal of the density, as a part that circulates on its level sets and a part that balances the noise.

**Setting.** States $x \in \mathbb{R}^d$ follow a Langevin equation $\dot x = f(x) + \omega$. Here $f$ is the drift (flow) and $\omega$ is Gaussian white noise of diffusion matrix $\Gamma(x)$, a symmetric $d \times d$ matrix with entries $\Gamma_{ij}(x)$. The associated Fokker–Planck equation for a density $p(x,t)$ is

$$\partial_t p = -\sum_{i=1}^d \frac{\partial}{\partial x_i}\big(f_i\, p\big) + \sum_{i,j=1}^d \frac{\partial^2}{\partial x_i\,\partial x_j}\big(\Gamma_{ij}\, p\big),$$

and it has a non-equilibrium steady-state (NESS) density $p(x)$, a time-independent solution. $\nabla$ is the gradient with respect to $x$. $Q(x)$ is a $d \times d$ matrix field with entries $Q_{ij}(x)$ in row $i$ and column $j$, and $Q^{\mathsf T}$ is its transpose.

**Theorem.** With surprisal $\mathfrak{J}(x) = -\log p(x)$, the flow can be written

$$f(x) = \big(Q(x) - \Gamma(x)\big)\nabla \mathfrak{J}(x) - \Lambda(x), \qquad \Lambda(x)_i = \sum_{j=1}^d \frac{\partial}{\partial x_j}\big(Q_{ij}(x) - \Gamma_{ij}(x)\big),$$

where $Q = -Q^{\mathsf T}$ is skew-symmetric and $\Gamma$ is positive semidefinite (gradient descent on surprisal that balances the fluctuations). The solenoidal term $Q\nabla\mathfrak J$ is tangent to the level sets of $p$, since $\nabla\mathfrak J \cdot Q\nabla\mathfrak J = 0$, and the corrected probability current $j = p\,\big(Q\nabla\mathfrak J - \Lambda^Q\big)$, with $\Lambda^Q(x)_i = \sum_{j=1}^d \frac{\partial}{\partial x_j} Q_{ij}(x)$, is divergence-free. Equivalently $p \propto e^{-\mathfrak J}$ is stationary for this flow.

## Depends on

None.

## Proof depends on

- [Rotational drifts share the Gibbs stationary density](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence-flux-rotational-gibbs.md)

## Expansion

Substituting $f$ into the stationary Fokker–Planck equation shows that the dissipative part exactly balances diffusion, while the solenoidal part breaks detailed balance; the correction term vanishes when $Q$ and $\Gamma$ are constant.

## Sources

- M. J. D. Ramstead, D. A. R. Sakthivadivel, C. Heins, M. Koudahl, B. Millidge, L. Da Costa, B. Klein, K. J. Friston, "On Bayesian mechanics: a physics of and by beliefs", Interface Focus 13(3) (2023) 20220029, Section 3.3, Eqs (3.4)–(3.5), <https://doi.org/10.1098/rsfs.2022.0029>, PMCID PMC10198254.
