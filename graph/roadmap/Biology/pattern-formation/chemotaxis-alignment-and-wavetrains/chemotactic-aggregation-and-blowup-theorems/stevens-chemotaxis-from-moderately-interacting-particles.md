# Stevens' theorem deriving chemotaxis equations as the limit of moderately interacting stochastic particle systems

The Keller–Segel chemotaxis equations arise as the many-particle limit of interacting diffusions: bacteria drift up a mollified chemical density in the moderate-interaction scaling, and their empirical measures converge to the Keller–Segel solution.

For $N \in \mathbb{N}$ consider $N$ bacteria $X^{i,N}$ and $N$ chemical particles in $\mathbb{R}^d$, the bacteria solving $dX^{i,N} = \chi\nabla(W_N * \mu^N_c)(X^{i,N})\,dt + \sqrt{2}\,dB^i$, where $\mu^N_c$ is the empirical measure of the chemical particles, which are produced by bacteria and degraded at bounded rates, and $W_N(x) = N^{\beta}W(N^{\beta/d}x)$ is a smooth mollifier with $0 < \beta < 1$ in the moderate range of the source. Let the initial empirical measures converge to absolutely continuous limits with bounded smooth densities.

**Theorem (Stevens 2000).** Under the hypotheses above the empirical measures of bacteria and chemical converge in probability, on every finite time interval, to deterministic measures with densities $(\rho, c)$ solving

$$
\partial_t \rho = \Delta\rho - \chi\nabla\cdot(\rho\nabla c), \qquad \partial_t c = \eta\Delta c + \alpha\rho - \gamma c ,
$$

with the diffusion, production and degradation coefficients $\eta \ge 0$, $\alpha, \gamma \ge 0$ of the particle model, as long as the limit system has a unique smooth solution.

## Depends on

None.

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Particle model with moderate interaction scaling and its martingale formulation
2. Tightness of the empirical measures in the Skorokhod space
3. Identification of limit points and uniqueness of the limiting Keller–Segel system

## Sources

- [A. Stevens, *The Derivation of Chemotaxis Equations as Limit Dynamics of Moderately Interacting Stochastic Many-Particle Systems*, SIAM J. Appl. Math. 61 (2000), 183-212](https://doi.org/10.1137/S0036139998342065)
