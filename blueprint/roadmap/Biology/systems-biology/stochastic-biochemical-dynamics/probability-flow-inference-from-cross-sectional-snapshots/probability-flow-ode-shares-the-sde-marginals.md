# Probability flow ODE shares the SDE marginals

This page asks how the marginals of a stochastic model of cell states relate to a deterministic ODE. The ODE is built from the force, the diffusion tensor and the score of the marginals, and the question matters when a model must be fit to cross-sectional snapshots instead of trajectories.

Let cell states $x \in \mathbb{R}^d$ (for example gene expression) follow the Itô SDE $dx = f(x)\,dt + \sqrt{2}\,G(x)\,dW$. Here $f:\mathbb{R}^d \to \mathbb{R}^d$ is the force field, $G:\mathbb{R}^d \to \mathbb{R}^{d\times d}$ is the intrinsic noise model, $W$ is a standard $d$-dimensional Wiener process, and $D = GG^{\mathsf T}$ is the diffusion tensor. Let $p_t$ be the marginal density of $x(t)$ at time $t$. The marginals obey the Fokker-Planck equation

$$\partial_t p_t = -\nabla \cdot \big[f\, p_t - \nabla \cdot (D\, p_t)\big].$$

Here $\nabla\cdot$ is the divergence. For the matrix field $D$, $\nabla \cdot D(x)$ is the vector with components $\sum_j \partial_{x_j} D_{ij}(x)$. The score is $\nabla \log p_t(x)$, the gradient of the logarithm of the marginal density.

**Theorem.** The deterministic ODE

$$\frac{dx}{dt} = f(x) - \nabla \cdot D(x) - D(x)\, \nabla \log p_t(x),$$

started from $x(0) \sim p_0$, has the same marginals $p_t$ as the SDE for all $t \ge 0$.

Hence a force can be fit to snapshots by estimating the score $\nabla \log p_t$ and pushing samples forward with this ODE instead of simulating the SDE.

## Expansion

Writing the Fokker-Planck equation as a continuity equation $\partial_t p_t + \nabla\cdot(v_t p_t) = 0$ with velocity $v_t = f - \nabla\cdot(D p_t)/p_t = f - \nabla\cdot D - D\nabla\log p_t$ (for symmetric $D$) shows that the ODE transports $p_0$ along the same path of marginals.

## Sources

- S. Maddu, V. Chardès, M. J. Shelley, "Learning stochastic processes with intrinsic noise from cross-sectional biological data", Proceedings of the National Academy of Sciences of the USA (2025), Section 2, Eq. 5. <https://doi.org/10.1073/pnas.2420621122> (PMC12452938)
