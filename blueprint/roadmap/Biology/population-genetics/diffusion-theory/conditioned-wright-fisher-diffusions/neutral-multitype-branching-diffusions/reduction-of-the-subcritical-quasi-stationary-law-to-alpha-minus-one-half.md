# Reduction of the subcritical quasi-stationary law to α = −½

Let $P$ be a stochastic $d \times d$ matrix, not necessarily irreducible, and let $\mathbf x_0 \in \mathbb R_+^d$ with $\sum_i x_{0i} = 1$. For $\alpha < 0$ and $\theta > 0$, let $\mathbf X(t)$ be the neutral multitype branching diffusion with generator $\mathcal L = \frac12\sum_{i=1}^d x_i\partial_{x_i}^2 + \alpha\sum_{i=1}^d x_i\partial_{x_i} + \sum_{i,j=1}^d \gamma_{ji}x_j\partial_{x_i}$ and mutation rate matrix $\gamma_{ij} = \frac12\theta(P_{ij} - \delta_{ij})$ (the model of [Quasi-stationary allele distribution of a subcritical neutral multitype branching diffusion](quasi-stationary-allele-distribution-of-a-subcritical-neutral-multitype-branching-diffusion.md), without its irreducibility assumption), started at $\mathbf X(0) = \mathbf x_0$. Let $\phi = (\phi_1,\dots,\phi_d)$ with $\phi_i > 0$ for all $i$, and suppose that the Laplace transform of $\mathbf X(t)$ given survival, $\mathbb E\big[e^{-\sum_i \phi_i X_i(t)} \mid \sum_i X_i(t) > 0\big]$, tends to a limit $\zeta_{\alpha,\theta}(\phi)$ as $t \to \infty$. Let $\tilde{\mathbf X}(t)$ be the same diffusion with $\alpha = -\tfrac12$ and overall mutation rate $\theta/(2|\alpha|)$, started at $\tilde{\mathbf X}(0) = 2|\alpha|\,\mathbf x_0$, and suppose that the Laplace transform of $\tilde{\mathbf X}(t)$ given survival at $\phi/(2|\alpha|)$ tends to a limit $\zeta_{-1/2,\,\theta/(2|\alpha|)}\big(\phi/(2|\alpha|)\big)$ as $t \to \infty$. Then

$$\zeta_{\alpha,\theta}(\phi) = \zeta_{-1/2,\,\theta/(2|\alpha|)}\big(\phi/(2|\alpha|)\big).$$

## Expansion

Statement prerequisites:

- [Quasi-stationary allele distribution of a subcritical neutral multitype branching diffusion](quasi-stationary-allele-distribution-of-a-subcritical-neutral-multitype-branching-diffusion.md)

## Sources

- Conrad J. Burden and Robert C. Griffiths, "The stationary and quasi-stationary properties of neutral multi-type branching process diffusions", *Stochastic Models* 39 (2023), 185–218, <https://doi.org/10.1080/15326349.2022.2083167>. Numbering as in the preprint arXiv:2107.13197v3, <https://arxiv.org/abs/2107.13197v3>: Section 5.1 (Eqs. (27)–(29)).
