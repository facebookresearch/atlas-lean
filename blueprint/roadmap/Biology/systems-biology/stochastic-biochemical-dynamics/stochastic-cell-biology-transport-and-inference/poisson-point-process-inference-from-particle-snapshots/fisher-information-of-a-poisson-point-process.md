# Fisher information of a Poisson point process

This page computes the Fisher information matrix of the point-process likelihood of a snapshot of particle positions. That matrix measures how much a snapshot reveals about the parameters of its intensity, and the page expresses it as an integral over the domain involving the intensity alone.

Let $\Omega \subset \mathbb{R}^d$ be an open domain with compact closure. Let a snapshot $\vec x = \{x_1, \dots, x_n\}$ be a Poisson point process on $\Omega$ with intensity $u(x;\theta)$, which depends on a parameter vector $\theta = (\theta_1, \theta_2, \dots)$. This means that for disjoint Borel sets $A_1, \dots, A_K \subset \Omega$, the numbers $N(A_k)$ of points in $A_k$ are independent and $N(A_k) \sim \mathrm{Pois}\big(\int_{A_k} u(x;\theta)\,dx\big)$. One example is the birth–diffusion–death intensity with $\theta = (\lambda, \mu)$. In that example, $\lambda = \kappa_+ L_0^2/D$ and $\mu = \kappa_- L_0^2/D$ are the nondimensional birth and death rates. Here $\kappa_+$ is the rate at which particles are born, $\kappa_-$ is the rate at which they switch state (die), $D$ is their diffusivity and $L_0$ is a typical cell size. The point-process likelihood is

$$ L(\theta;\vec x) = \Big(\prod_{i=1}^{n} u(x_i;\theta)\Big)\, \exp\Big(-\int_\Omega u(x;\theta)\, dx\Big) . $$

Its information matrix has the entries $I_{ij}(\theta) = \mathbb{E}_\theta\big[\partial_{\theta_i} \log L(\theta;\vec x)\,\partial_{\theta_j} \log L(\theta;\vec x)\big]$. The expectation $\mathbb{E}$ is taken over both the number and the positions of the points. In Campbell's formula, $g$ is any measurable function on $\Omega$.

**Proposition.** By Campbell's formula $\mathbb{E}\sum_i g(x_i) = \int_\Omega g\,u$, the information matrix of the point-process likelihood is
$$ I_{ij}(\theta) = \int_\Omega \frac{\partial_{\theta_i} u(x;\theta)\, \partial_{\theta_j} u(x;\theta)}{u(x;\theta)}\, dx . $$

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $u > 0$ when $\lambda > 0$, the diagonal entries are positive. D-optimal designs maximize $\det I$, and cell-to-cell geometric heterogeneity can increase it for some parameter regimes.

## Sources

- Christopher E. Miles, Scott A. McKinley, Fangyuan Ding, Richard B. Lehoucq, "Inferring Stochastic Rates from Heterogeneous Snapshots of Particle Positions", Bulletin of Mathematical Biology 86 (2024), 74, <https://doi.org/10.1007/s11538-024-01301-4>. Published version of arXiv:2311.04880, cited next; locators there refer to the arXiv version.
- C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, "Inferring stochastic rates from heterogeneous snapshots of particle positions", arXiv:2311.04880 (2023), Section 3.1 (Campbell–Hardy formula and the information matrix). <https://doi.org/10.48550/arXiv.2311.04880>
